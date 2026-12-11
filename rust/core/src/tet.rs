// SPDX-License-Identifier: GPL-3.0-or-later
//! The tetrahedral-mesh checks T1–T5, with the same results and order as `tetCheck` in
//! `lean/Certimesh/Check/Tet.lean`.

use crate::check::{EdgeFaces, Report, check};
use crate::exact::orient3d;
use crate::msh::Msh;
use crate::parse::{Index, Mesh};
use serde_json::{Value, json};
use std::collections::{HashMap, HashSet};

pub type Key = [usize; 3];

#[derive(Clone, Debug, Default)]
pub struct TetReport {
    pub out_of_range: Vec<usize>,
    pub repeated_index: Vec<usize>,
    pub flat: Vec<usize>,
    pub inverted: Vec<usize>,
    pub non_conforming: Vec<(Key, Vec<usize>)>,
    pub misoriented: Vec<(Key, Vec<usize>)>,
    /// Boundary faces, outward, with (tet number, face 1–4) each comes from.
    pub boundary: Vec<[usize; 3]>,
    pub origins: Vec<(usize, usize)>,
    pub surface: Report,
    pub isolated: Vec<usize>,
}

impl TetReport {
    pub fn check1(&self) -> bool {
        self.out_of_range.is_empty() && self.repeated_index.is_empty()
    }
    pub fn check2(&self) -> bool {
        self.flat.is_empty() && self.inverted.is_empty()
    }
    pub fn check3(&self) -> bool {
        self.non_conforming.is_empty()
    }
    pub fn check4(&self) -> bool {
        self.misoriented.is_empty()
    }
    pub fn check5(&self) -> bool {
        self.surface.ok()
    }
    pub fn ok(&self) -> bool {
        self.check1() && self.check2() && self.check3() && self.check4() && self.check5()
    }
}

/// The four faces, outward for a positive tet (`Tet.faces`).
pub fn faces(t: &[usize; 4]) -> [[usize; 3]; 4] {
    let [a, b, c, d] = *t;
    [[b, c, d], [a, d, c], [a, b, d], [a, c, b]]
}

fn key(f: &[usize; 3]) -> Key {
    let mut k = *f;
    k.sort_unstable();
    k
}

fn rot(f: &[usize; 3]) -> Key {
    let [a, b, c] = *f;
    if a <= b && a <= c {
        [a, b, c]
    } else if b <= c {
        [b, c, a]
    } else {
        [c, a, b]
    }
}

fn group(m: &Msh, valid: &[bool], k: fn(&[usize; 3]) -> Key) -> HashMap<Key, Vec<usize>> {
    let mut map: HashMap<Key, Vec<usize>> = HashMap::new();
    for (i, t) in m.tets.iter().enumerate() {
        if valid[i] {
            for f in faces(t) {
                map.entry(k(&f)).or_default().push(i + 1);
            }
        }
    }
    map
}

fn at_least(map: &HashMap<Key, Vec<usize>>, n: usize) -> Vec<(Key, Vec<usize>)> {
    let mut v: Vec<_> = map
        .iter()
        .filter(|(_, ts)| ts.len() >= n)
        .map(|(k, ts)| (*k, ts.clone()))
        .collect();
    v.sort_unstable();
    v
}

pub fn tet_check(m: &Msh) -> TetReport {
    let n = m.vertices.len();
    let mut r = TetReport::default();
    let mut valid = vec![false; m.tets.len()];
    for (i, t) in m.tets.iter().enumerate() {
        let k = i + 1;
        let in_range = t.iter().all(|&v| v >= 1 && v <= n);
        let distinct = (0..4).all(|x| (x + 1..4).all(|y| t[x] != t[y]));
        if !in_range {
            r.out_of_range.push(k);
        }
        if !distinct {
            r.repeated_index.push(k);
        }
        if in_range && distinct {
            valid[i] = true;
            let p = t.map(|v| m.vertices[v - 1]);
            match orient3d(p[0], p[1], p[2], p[3]) {
                0 => r.flat.push(k),
                -1 => r.inverted.push(k),
                _ => {}
            }
        }
    }
    let und = group(m, &valid, key);
    r.non_conforming = at_least(&und, 3);
    r.misoriented = at_least(&group(m, &valid, rot), 2);
    for (i, t) in m.tets.iter().enumerate() {
        if valid[i] {
            for (j, f) in faces(t).iter().enumerate() {
                if und[&key(f)].len() == 1 {
                    r.boundary.push(*f);
                    r.origins.push((i + 1, j + 1));
                }
            }
        }
    }
    r.surface = check(&Mesh {
        vertices: m.vertices.clone(),
        faces: r
            .boundary
            .iter()
            .map(|f| Index::face_n(f.map(|v| v as u128)))
            .collect(),
    });
    let used: HashSet<usize> = m.tets.iter().flatten().copied().collect();
    r.isolated = (1..=n).filter(|i| !used.contains(i)).collect();
    r
}

/// Gmsh names: vertex numbers → node tags, tet numbers → element tags, boundary faces →
/// (element tag, face 1–4).
pub struct Names<'a> {
    pub msh: &'a Msh,
    pub origins: &'a [(usize, usize)],
}

fn tag(a: &[u64], i: usize) -> u64 {
    if i == 0 {
        0
    } else {
        a.get(i - 1).copied().unwrap_or(0)
    }
}

impl Names<'_> {
    pub fn node(&self, i: usize) -> u64 {
        tag(&self.msh.node_tags, i)
    }
    pub fn tet(&self, k: usize) -> u64 {
        tag(&self.msh.tet_tags, k)
    }
    pub fn bface(&self, j: usize) -> (u64, usize) {
        let (k, i) = if j == 0 {
            (0, 0)
        } else {
            self.origins.get(j - 1).copied().unwrap_or((0, 0))
        };
        (self.tet(k), i)
    }
}

impl TetReport {
    /// The same JSON as `certimesh --json model.msh` (Lean).
    pub fn to_json(&self, file: &str, nm: &Names) -> Value {
        let s = &self.surface;
        let tets = |l: &[usize]| -> Value { l.iter().map(|&k| nm.tet(k)).collect() };
        let face_tets = |l: &[(Key, Vec<usize>)]| -> Value {
            l.iter()
                .map(|(f, ts)| json!({"face": f.map(|i| nm.node(i)), "tets": tets(ts)}))
                .collect()
        };
        let bf = |j: usize| -> Value {
            let (t, i) = nm.bface(j);
            json!([t, i])
        };
        let edges = |l: &[EdgeFaces]| -> Value {
            l.iter()
                .map(|x| {
                    json!({"edge": [nm.node(x.edge.0), nm.node(x.edge.1)],
                           "faces": x.faces.iter().map(|&j| bf(j)).collect::<Vec<_>>()})
                })
                .collect()
        };
        json!({
            "file": file,
            "kind": "tetrahedra",
            "nodes": nm.msh.vertices.len(),
            "tetrahedra": nm.msh.tets.len(),
            "ok": self.ok(),
            "checks": {
                "indices": {"ok": self.check1(), "out_of_range_tets": tets(&self.out_of_range),
                            "repeated_node_tets": tets(&self.repeated_index)},
                "volume": {"ok": self.check2(), "flat_tets": tets(&self.flat),
                           "inverted_tets": tets(&self.inverted)},
                "faces": {"ok": self.check3(), "shared_by_3_or_more": face_tets(&self.non_conforming)},
                "orientation": {"ok": self.check4(), "same_side_faces": face_tets(&self.misoriented)},
                "boundary": {
                    "ok": self.check5(),
                    "faces": self.boundary.len(),
                    "degenerate_faces": s.degenerate.iter().map(|&j| bf(j)).collect::<Vec<_>>(),
                    "open_edges": edges(&s.boundary),
                    "non_manifold_edges": edges(&s.non_manifold),
                    "misoriented_edges": edges(&s.misoriented),
                    "self_intersections": s.self_intersections.iter()
                        .map(|&(a, b)| json!([bf(a), bf(b)])).collect::<Vec<_>>(),
                    "pinched_nodes": s.pinched.iter().map(|&i| nm.node(i)).collect::<Vec<_>>(),
                    "volume_sign": s.volume_sign,
                },
            },
            "warnings": {
                "unused_nodes": self.isolated.iter().map(|&i| nm.node(i)).collect::<Vec<_>>(),
                "no_tets": nm.msh.tets.is_empty(),
            },
        })
    }
}
