//! STL (binary or ASCII), read exactly as `lean/MeshCheck/Parse/Stl.lean` reads it.

use crate::parse::{Index, Mesh, parse_double};
use std::collections::HashMap;

#[derive(Default)]
struct Welder {
    index: HashMap<[u64; 3], usize>,
    mesh: Mesh,
}

impl Welder {
    fn vertex(&mut self, p: [f64; 3]) -> usize {
        // exact position; -0 and +0 are the same number
        let key = p.map(|c| if c == 0.0 { 0u64 } else { c.to_bits() });
        let next = self.mesh.vertices.len() + 1;
        *self.index.entry(key).or_insert_with(|| {
            self.mesh
                .vertices
                .push(p.map(|c| if c == 0.0 { 0.0 } else { c }));
            next
        })
    }
    fn facet(&mut self, p: [[f64; 3]; 3]) {
        let f = p.map(|q| Index::N(self.vertex(q) as u128));
        self.mesh.faces.push(f);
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
    Ok(w.mesh)
}

fn tokens(text: &str) -> Vec<(&str, usize)> {
    let mut out = Vec::new();
    for (n, line) in text.split('\n').enumerate() {
        for t in line.split([' ', '\t', '\r']) {
            if !t.is_empty() {
                out.push((t, n + 1));
            }
        }
    }
    out
}

fn parse_ascii(text: &str) -> Result<Mesh, String> {
    let toks = tokens(text);
    let kw = |i: usize| {
        toks.get(i)
            .map(|t| t.0.to_ascii_lowercase())
            .unwrap_or_default()
    };
    let expect = |i: usize, k: &str| match toks.get(i) {
        None => Err(format!("end of file: expected {k}")),
        Some((t, n)) => {
            if t.eq_ignore_ascii_case(k) {
                Ok(())
            } else {
                Err(format!("line {n}: expected {k}, found {t}"))
            }
        }
    };
    // the name after `solid` / `endsolid`: the rest of its line, up to a keyword that starts
    // the next part (so that a whole file on one line still reads)
    let skip_name = |i: usize, stop: &str| {
        let n = toks.get(i).map_or(0, |t| t.1);
        let mut j = i + 1;
        while j < toks.len() && toks[j].1 == n && kw(j) != stop && kw(j) != "endsolid" {
            j += 1;
        }
        j
    };
    let mut w = Welder::default();
    let mut i = 0;
    while i < toks.len() {
        expect(i, "solid")?;
        i = skip_name(i, "facet");
        let mut in_solid = true;
        while in_solid && i < toks.len() {
            if kw(i) == "endsolid" {
                i = skip_name(i, "solid");
                in_solid = false;
            } else {
                expect(i, "facet")?;
                expect(i + 1, "normal")?;
                i += 5;
                expect(i, "outer")?;
                expect(i + 1, "loop")?;
                i += 2;
                let mut pts: Vec<[f64; 3]> = Vec::new();
                while kw(i) == "vertex" {
                    let n = toks[i].1;
                    let num = |j: usize| match toks.get(j) {
                        None => Err("end of file in a vertex".to_string()),
                        Some((t, n2)) => {
                            if *n2 != n {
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
                expect(i, "endloop")?;
                if pts.len() != 3 {
                    return Err(format!("line {line}: facet with {} vertices", pts.len()));
                }
                expect(i + 1, "endfacet")?;
                i += 2;
                w.facet([pts[0], pts[1], pts[2]]);
            }
        }
    }
    Ok(w.mesh)
}

/// Parse an STL file from its bytes.
pub fn parse_stl(b: &[u8]) -> Result<Mesh, String> {
    if is_binary(b) {
        return parse_binary(b);
    }
    let not_stl = || "not an STL file (neither binary nor ASCII)".to_string();
    let text = std::str::from_utf8(b).map_err(|_| not_stl())?;
    let text = text.strip_prefix('\u{FEFF}').unwrap_or(text);
    match tokens(text).first() {
        Some((t, _)) if t.eq_ignore_ascii_case("solid") => parse_ascii(text),
        _ => Err(not_stl()),
    }
}
