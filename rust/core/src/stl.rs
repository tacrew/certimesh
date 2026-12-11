// SPDX-License-Identifier: GPL-3.0-or-later
//! STL (binary or ASCII), read exactly as `lean/Certimesh/Parse/Stl.lean` reads it.

use crate::parse::{Index, Mesh, parse_double};

/// Corners with exactly the same coordinates (0 and -0 alike) become one vertex, numbered in
/// the order of their first corner, as the Lean parser does. By sorting, not hashing: the time
/// cannot be driven up by colliding keys.
#[derive(Default)]
struct Welder {
    corners: Vec<[f64; 3]>,
}

impl Welder {
    fn facet(&mut self, p: [[f64; 3]; 3]) {
        self.corners.extend(p);
    }
    fn mesh(self) -> Mesh {
        let c = self.corners;
        let key = |p: &[f64; 3]| p.map(|x| if x == 0.0 { 0u64 } else { x.to_bits() });
        let mut order: Vec<([u64; 3], usize)> =
            c.iter().enumerate().map(|(i, p)| (key(p), i)).collect();
        order.sort_unstable();
        // the first corner of each group of equal keys
        let mut rep = vec![0usize; c.len()];
        let mut g = 0;
        while g < order.len() {
            let (k, first) = order[g];
            while g < order.len() && order[g].0 == k {
                rep[order[g].1] = first;
                g += 1;
            }
        }
        drop(order);
        let mut id = vec![0usize; c.len()];
        let mut vertices = Vec::new();
        for (i, p) in c.iter().enumerate() {
            if rep[i] == i {
                vertices.push(p.map(|x| if x == 0.0 { 0.0 } else { x }));
                id[i] = vertices.len();
            }
        }
        let faces = rep
            .as_chunks::<3>()
            .0
            .iter()
            .map(|f| Index::face_n([0, 1, 2].map(|j| id[f[j]] as u128)))
            .collect();
        Mesh { vertices, faces }
    }
}

fn u32_at(b: &[u8], o: usize) -> usize {
    u32::from_le_bytes([b[o], b[o + 1], b[o + 2], b[o + 3]]) as usize
}

fn is_binary(b: &[u8]) -> bool {
    b.len() >= 84 && (84 + 50 * u32_at(b, 80) as u128) == b.len() as u128
}

fn parse_binary(b: &[u8]) -> Result<Mesh, String> {
    let mut w = Welder::default();
    for k in 0..u32_at(b, 80) {
        let o = 84 + 50 * k;
        let mut p = [[0.0; 3]; 3];
        for (j, q) in p.iter_mut().enumerate() {
            for (i, c) in q.iter_mut().enumerate() {
                let at = o + 12 * (j + 1) + 4 * i;
                let v = f32::from_le_bytes([b[at], b[at + 1], b[at + 2], b[at + 3]]);
                if !v.is_finite() {
                    return Err(format!("facet {}: a coordinate is infinite or NaN", k + 1));
                }
                *c = v as f64;
            }
        }
        w.facet(p);
    }
    Ok(w.mesh())
}

/// The whitespace-separated tokens of `text` with their line numbers (from 1), read lazily.
fn tokens(text: &str) -> impl Iterator<Item = (&str, usize)> {
    text.split('\n').enumerate().flat_map(|(n, line)| {
        line.split([' ', '\t', '\r'])
            .filter(|t| !t.is_empty())
            .map(move |t| (t, n + 1))
    })
}

/// Tokens by position, read ahead only as far as asked: positions only grow, so the ones
/// behind are dropped (a 250 MB file no longer becomes 20 million tokens at once).
struct Toks<'a, I: Iterator<Item = (&'a str, usize)>> {
    it: I,
    buf: std::collections::VecDeque<(&'a str, usize)>,
    base: usize,
}

impl<'a, I: Iterator<Item = (&'a str, usize)>> Toks<'a, I> {
    fn get(&mut self, i: usize) -> Option<(&'a str, usize)> {
        while self.base + self.buf.len() <= i {
            self.buf.push_back(self.it.next()?);
        }
        Some(self.buf[i - self.base])
    }
    fn forget_before(&mut self, i: usize) {
        while self.base < i && !self.buf.is_empty() {
            self.buf.pop_front();
            self.base += 1;
        }
    }
    fn is(&mut self, i: usize, k: &str) -> bool {
        self.get(i).is_some_and(|t| t.0.eq_ignore_ascii_case(k))
    }
    fn expect(&mut self, i: usize, k: &str) -> Result<(), String> {
        match self.get(i) {
            None => Err(format!("end of file: expected {k}")),
            Some((t, n)) => {
                if t.eq_ignore_ascii_case(k) {
                    Ok(())
                } else {
                    Err(format!("line {n}: expected {k}, found {t}"))
                }
            }
        }
    }
    /// Past the name after `solid` / `endsolid` at `i`: the rest of its line, up to `stop` or
    /// `endsolid`.
    fn skip_name(&mut self, i: usize, stop: &str) -> usize {
        let n = self.get(i).map_or(0, |t| t.1);
        let mut j = i + 1;
        while self.get(j).is_some_and(|t| t.1 == n) && !self.is(j, stop) && !self.is(j, "endsolid")
        {
            j += 1;
        }
        j
    }
}

fn parse_ascii(text: &str) -> Result<Mesh, String> {
    let mut toks = Toks {
        it: tokens(text),
        buf: Default::default(),
        base: 0,
    };
    let mut w = Welder::default();
    let mut i = 0;
    while toks.get(i).is_some() {
        toks.expect(i, "solid")?;
        i = toks.skip_name(i, "facet");
        let mut in_solid = true;
        while in_solid && toks.get(i).is_some() {
            toks.forget_before(i);
            if toks.is(i, "endsolid") {
                i = toks.skip_name(i, "solid");
                in_solid = false;
            } else {
                toks.expect(i, "facet")?;
                toks.expect(i + 1, "normal")?;
                i += 5;
                toks.expect(i, "outer")?;
                toks.expect(i + 1, "loop")?;
                i += 2;
                let mut pts: Vec<[f64; 3]> = Vec::new();
                while toks.is(i, "vertex") {
                    let n = toks.get(i).map_or(0, |t| t.1);
                    let mut num = |j: usize| match toks.get(j) {
                        None => Err("end of file in a vertex".to_string()),
                        Some((t, n2)) => {
                            if n2 != n {
                                Err(format!("line {n}: a vertex needs 3 coordinates"))
                            } else {
                                parse_double(t).map_err(|e| format!("line {n}: {e}"))
                            }
                        }
                    };
                    pts.push([num(i + 1)?, num(i + 2)?, num(i + 3)?]);
                    i += 4;
                }
                let line = toks.get(i).map_or(0, |t| t.1);
                toks.expect(i, "endloop")?;
                if pts.len() != 3 {
                    return Err(format!("line {line}: facet with {} vertices", pts.len()));
                }
                toks.expect(i + 1, "endfacet")?;
                i += 2;
                w.facet([pts[0], pts[1], pts[2]]);
            }
        }
    }
    Ok(w.mesh())
}

pub fn parse_stl(b: &[u8]) -> Result<Mesh, String> {
    if is_binary(b) {
        return parse_binary(b);
    }
    let not_stl = || "not an STL file (neither binary nor ASCII)".to_string();
    let text = std::str::from_utf8(b).map_err(|_| not_stl())?;
    let text = text.strip_prefix('\u{FEFF}').unwrap_or(text);
    match tokens(text).next() {
        Some((t, _)) if t.eq_ignore_ascii_case("solid") => parse_ascii(text),
        _ => Err(not_stl()),
    }
}
