// SPDX-License-Identifier: GPL-3.0-or-later
//! Gmsh MSH (ASCII 2.x / 4.1), read exactly as `lean/Certimesh/Parse/Msh.lean` reads it.

use crate::parse::parse_double;
use std::collections::HashMap;

/// A parsed MSH file: vertices and tets (vertex numbers 1-based, 0 = unknown node tag), with the
/// Gmsh tags of both.
#[derive(Clone, Debug, Default)]
pub struct Msh {
    pub vertices: Vec<[f64; 3]>,
    pub tets: Vec<[usize; 4]>,
    pub node_tags: Vec<u64>,
    pub tet_tags: Vec<u64>,
}

const OTHER_VOLUME_TYPES: [u64; 15] = [5, 6, 7, 11, 12, 13, 14, 17, 18, 19, 29, 30, 31, 92, 93];

fn parse_nat(s: &str) -> Result<u64, String> {
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
        return Err(format!("not a number: {s}"));
    }
    let t = s.trim_start_matches('0');
    if t.len() > 20 {
        return Err(format!("number too large: {s}"));
    }
    match t.parse::<u128>() {
        Ok(v) if v < 1 << 64 => Ok(v as u64),
        Ok(_) => Err(format!("number too large: {s}")),
        Err(_) => Ok(0), // only zeros
    }
}

fn at<T>(n: usize, r: Result<T, String>) -> Result<T, String> {
    r.map_err(|e| format!("line {n}: {e}"))
}

struct Reader<'a> {
    lines: Vec<Vec<&'a str>>,
    i: usize,
}

impl<'a> Reader<'a> {
    fn next(&mut self, what: &str) -> Result<(Vec<&'a str>, usize), String> {
        if self.i < self.lines.len() {
            self.i += 1;
            Ok((self.lines[self.i - 1].clone(), self.i))
        } else {
            Err(format!("end of file in {what}"))
        }
    }

    fn expect_end(&mut self, name: &str) -> Result<(), String> {
        let (toks, n) = self.next(&format!("${name}"))?;
        if toks.first() == Some(&format!("$End{name}").as_str()) {
            Ok(())
        } else {
            Err(format!("line {n}: expected $End{name}"))
        }
    }
}

fn point(n: usize, xs: &[&str]) -> Result<[f64; 3], String> {
    if xs.len() < 3 {
        return at(n, Err("a node needs 3 coordinates".into()));
    }
    Ok([
        at(n, parse_double(xs[0]))?,
        at(n, parse_double(xs[1]))?,
        at(n, parse_double(xs[2]))?,
    ])
}

fn four(n: usize, toks: &[&str]) -> Result<(), String> {
    if toks.len() == 4 {
        Ok(())
    } else {
        Err(format!("line {n}: expected 4 numbers"))
    }
}

fn nodes_v2(r: &mut Reader) -> Result<Vec<(u64, [f64; 3])>, String> {
    let (toks, n) = r.next("$Nodes")?;
    let count = match toks[..] {
        [c] => at(n, parse_nat(c))?,
        _ => return Err(format!("line {n}: expected the number of nodes")),
    };
    let mut out = Vec::new();
    for _ in 0..count {
        let (toks, n) = r.next("$Nodes")?;
        match toks.split_first() {
            Some((tag, rest)) => {
                let tag = at(n, parse_nat(tag))?;
                out.push((tag, point(n, rest)?));
            }
            None => return Err(format!("line {n}: expected a node")),
        }
    }
    r.expect_end("Nodes")?;
    Ok(out)
}

fn nodes_v4(r: &mut Reader) -> Result<Vec<(u64, [f64; 3])>, String> {
    let (toks, n) = r.next("$Nodes")?;
    four(n, &toks)?;
    let blocks = at(n, parse_nat(toks[0]))?;
    let total = at(n, parse_nat(toks[1]))?;
    let mut out = Vec::new();
    for _ in 0..blocks {
        let (toks, n) = r.next("$Nodes")?;
        four(n, &toks)?;
        let count = at(n, parse_nat(toks[3]))?;
        let mut tags = Vec::new();
        for _ in 0..count {
            let (toks, n) = r.next("$Nodes")?;
            match toks[..] {
                [t] => tags.push(at(n, parse_nat(t))?),
                _ => return Err(format!("line {n}: expected a node tag")),
            }
        }
        for t in tags {
            let (toks, n) = r.next("$Nodes")?;
            out.push((t, point(n, &toks)?));
        }
    }
    if out.len() as u128 != total as u128 {
        return Err(format!(
            "$Nodes: {} nodes, but the header says {total}",
            out.len()
        ));
    }
    r.expect_end("Nodes")?;
    Ok(out)
}

/// A tet's four node tags, or nothing for an element that is not a volume.
fn element(n: usize, ty: u64, nodes: &[&str]) -> Result<Option<[u64; 4]>, String> {
    if ty == 4 {
        if nodes.len() < 4 {
            return at(n, Err("a tetrahedron needs 4 nodes".into()));
        }
        let mut t = [0; 4];
        for (i, x) in nodes[..4].iter().enumerate() {
            t[i] = at(n, parse_nat(x))?;
        }
        Ok(Some(t))
    } else if OTHER_VOLUME_TYPES.contains(&ty) {
        at(
            n,
            Err(format!(
                "element type {ty} is not supported (only 4-node tetrahedra)"
            )),
        )
    } else {
        Ok(None)
    }
}

fn elements_v2(r: &mut Reader) -> Result<Vec<(u64, [u64; 4])>, String> {
    let (toks, n) = r.next("$Elements")?;
    let count = match toks[..] {
        [c] => at(n, parse_nat(c))?,
        _ => return Err(format!("line {n}: expected the number of elements")),
    };
    let mut out = Vec::new();
    for _ in 0..count {
        let (toks, n) = r.next("$Elements")?;
        if toks.len() < 3 {
            return Err(format!("line {n}: expected an element"));
        }
        let ntags = at(n, parse_nat(toks[2]))?;
        let rest = &toks[3..];
        if (rest.len() as u64) < ntags {
            return Err(format!("line {n}: too few tags"));
        }
        let ty = at(n, parse_nat(toks[1]))?;
        if let Some(t) = element(n, ty, &rest[ntags as usize..])? {
            out.push((at(n, parse_nat(toks[0]))?, t));
        }
    }
    r.expect_end("Elements")?;
    Ok(out)
}

fn elements_v4(r: &mut Reader) -> Result<Vec<(u64, [u64; 4])>, String> {
    let (toks, n) = r.next("$Elements")?;
    four(n, &toks)?;
    let blocks = at(n, parse_nat(toks[0]))?;
    let total = at(n, parse_nat(toks[1]))?;
    let mut out = Vec::new();
    let mut seen: u128 = 0;
    for _ in 0..blocks {
        let (toks, n) = r.next("$Elements")?;
        four(n, &toks)?;
        let ty = at(n, parse_nat(toks[2]))?;
        let count = at(n, parse_nat(toks[3]))?;
        for _ in 0..count {
            let (toks, n) = r.next("$Elements")?;
            seen += 1;
            match toks.split_first() {
                Some((tag, nodes)) => {
                    if let Some(t) = element(n, ty, nodes)? {
                        out.push((at(n, parse_nat(tag))?, t));
                    }
                }
                None => return Err(format!("line {n}: expected an element")),
            }
        }
    }
    if seen != total as u128 {
        return Err(format!(
            "$Elements: {seen} elements, but the header says {total}"
        ));
    }
    r.expect_end("Elements")?;
    Ok(out)
}

/// Parse a whole MSH text. Errors as in Lean.
pub fn parse_msh(text: &str) -> Result<Msh, String> {
    let text = text.strip_prefix('\u{feff}').unwrap_or(text);
    let mut r = Reader {
        lines: text
            .split('\n')
            .map(|l| {
                l.split([' ', '\t', '\r'])
                    .filter(|t| !t.is_empty())
                    .collect()
            })
            .collect(),
        i: 0,
    };
    let mut v4: Option<bool> = None;
    let mut nodes: Option<Vec<(u64, [f64; 3])>> = None;
    let mut elems: Option<Vec<(u64, [u64; 4])>> = None;
    while r.i < r.lines.len() {
        let (toks, n) = r.next("")?;
        match toks.first() {
            Some(&"$MeshFormat") => {
                if v4.is_some() {
                    return Err(format!("line {n}: a second $MeshFormat"));
                }
                let (toks, n) = r.next("$MeshFormat")?;
                if toks.len() < 2 {
                    return Err(format!("line {n}: expected the version"));
                }
                if toks[1] != "0" {
                    return Err(format!("line {n}: binary MSH is not supported"));
                }
                if toks[0] == "4.1" {
                    v4 = Some(true);
                } else if toks[0].starts_with("2.") {
                    v4 = Some(false);
                } else {
                    return Err(format!(
                        "line {n}: MSH version {} is not supported (2.x and 4.1 only)",
                        toks[0]
                    ));
                }
                r.expect_end("MeshFormat")?;
            }
            Some(&"$Nodes") => {
                let Some(v) = v4 else {
                    return Err(format!("line {n}: $Nodes before $MeshFormat"));
                };
                if nodes.is_some() {
                    return Err(format!("line {n}: a second $Nodes"));
                }
                nodes = Some(if v {
                    nodes_v4(&mut r)?
                } else {
                    nodes_v2(&mut r)?
                });
            }
            Some(&"$Elements") => {
                let Some(v) = v4 else {
                    return Err(format!("line {n}: $Elements before $MeshFormat"));
                };
                if elems.is_some() {
                    return Err(format!("line {n}: a second $Elements"));
                }
                elems = Some(if v {
                    elements_v4(&mut r)?
                } else {
                    elements_v2(&mut r)?
                });
            }
            Some(s) if s.starts_with('$') => {
                let name = s[1..].to_string();
                let end = format!("$End{name}");
                loop {
                    let (toks, _) = r.next(&format!("${name} (not closed)"))?;
                    if toks.first() == Some(&end.as_str()) {
                        break;
                    }
                }
            }
            _ => {}
        }
    }
    let ns = nodes.ok_or("no $Nodes section")?;
    let es = elems.ok_or("no $Elements section")?;
    let mut pos: HashMap<u64, usize> = HashMap::new();
    for (k, (t, _)) in ns.iter().enumerate() {
        if pos.insert(*t, k + 1).is_some() {
            return Err(format!("node tag {t} appears twice"));
        }
    }
    let num = |t: &u64| pos.get(t).copied().unwrap_or(0);
    Ok(Msh {
        vertices: ns.iter().map(|x| x.1).collect(),
        tets: es.iter().map(|(_, t)| t.each_ref().map(num)).collect(),
        node_tags: ns.iter().map(|x| x.0).collect(),
        tet_tags: es.iter().map(|x| x.0).collect(),
    })
}
