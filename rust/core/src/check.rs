//! The six checks and the warnings, with the same results and order as `check` in
//! `lean/MeshCheck/Check/Checker.lean`.

use crate::exact::cross_is_zero;
use crate::intersect::{Tri, self_intersections};
use crate::parse::{Index, Mesh};
use serde_json::{Value, json};
use std::collections::{HashMap, HashSet};

/// An edge (or directed edge) with the faces on it, all numbers 1-based.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EdgeFaces {
    pub edge: (usize, usize),
    pub faces: Vec<usize>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Report {
    pub vertices: usize,
    pub faces: usize,
    pub out_of_range: Vec<usize>,
    pub repeated_index: Vec<usize>,
    pub degenerate: Vec<usize>,
    /// Undirected, as `(min, max)`.
    pub boundary: Vec<EdgeFaces>,
    pub non_manifold: Vec<EdgeFaces>,
    /// Directed edges walked by two or more faces.
    pub misoriented: Vec<EdgeFaces>,
    /// Pairs `(k₁, k₂)`, `k₁ < k₂`, of proper faces that meet outside their shared part.
    pub self_intersections: Vec<(usize, usize)>,
    pub isolated: Vec<usize>,
}

impl Report {
    pub fn check1(&self) -> bool {
        self.out_of_range.is_empty() && self.repeated_index.is_empty()
    }
    pub fn check2(&self) -> bool {
        self.degenerate.is_empty()
    }
    pub fn check3(&self) -> bool {
        self.boundary.is_empty() && self.non_manifold.is_empty()
    }
    pub fn check4(&self) -> bool {
        self.misoriented.is_empty()
    }
    pub fn check5(&self) -> bool {
        self.check1() && self.check2() && self.check3() && self.check4() && self.boundary.is_empty()
    }
    pub fn check6(&self) -> bool {
        self.self_intersections.is_empty()
    }
    pub fn ok(&self) -> bool {
        self.check5() && self.check6()
    }

    /// The same JSON as `meshcheck --json` (Lean), given the file name.
    pub fn to_json(&self, file: &str) -> Value {
        let edges = |l: &[EdgeFaces]| -> Value {
            l.iter()
                .map(|x| json!({"edge": [x.edge.0, x.edge.1], "faces": x.faces}))
                .collect()
        };
        json!({
            "file": file,
            "vertices": self.vertices,
            "faces": self.faces,
            "ok": self.ok(),
            "checks": {
                "indices": {"ok": self.check1(), "out_of_range_faces": self.out_of_range,
                            "repeated_index_faces": self.repeated_index},
                "degenerate": {"ok": self.check2(), "faces": self.degenerate},
                "edges": {"ok": self.check3(), "boundary": edges(&self.boundary),
                          "non_manifold": edges(&self.non_manifold)},
                "orientation": {"ok": self.check4(), "edges": edges(&self.misoriented)},
                "watertight": {"ok": self.check5()},
                "self_intersection": {"ok": self.check6(), "pairs": self.self_intersections
                    .iter().map(|&(a, b)| json!([a, b])).collect::<Vec<_>>()},
            },
            "warnings": {"isolated_vertices": self.isolated, "no_faces": self.faces == 0},
        })
    }
}

fn group(
    entries: impl Iterator<Item = ((usize, usize), usize)>,
    keep: impl Fn(usize) -> bool,
) -> Vec<EdgeFaces> {
    let mut map: HashMap<(usize, usize), Vec<usize>> = HashMap::new();
    for (e, k) in entries {
        map.entry(e).or_default().push(k);
    }
    let mut out: Vec<EdgeFaces> = map
        .into_iter()
        .filter(|(_, ks)| keep(ks.len()))
        .map(|(edge, mut faces)| {
            faces.sort_unstable();
            EdgeFaces { edge, faces }
        })
        .collect();
    out.sort_unstable_by_key(|x| x.edge);
    out
}

pub fn check(m: &Mesh) -> Report {
    let n = m.vertices.len();
    let mut r = Report {
        vertices: n,
        faces: m.faces.len(),
        ..Default::default()
    };
    // valid faces as 1-based vertex numbers
    let mut valid: Vec<(usize, [usize; 3])> = Vec::with_capacity(m.faces.len());
    let mut proper: Vec<Tri> = Vec::with_capacity(m.faces.len());
    for (i, f) in m.faces.iter().enumerate() {
        let k = i + 1;
        let pos = f.clone().map(|x| x.position(n));
        let in_range = pos.iter().all(Option::is_some);
        let distinct = f[0] != f[1] && f[1] != f[2] && f[0] != f[2];
        if !in_range {
            r.out_of_range.push(k);
        }
        if !distinct {
            r.repeated_index.push(k);
        }
        if in_range && distinct {
            let [a, b, c] = pos.map(Option::unwrap);
            let p = [m.vertices[a], m.vertices[b], m.vertices[c]];
            if cross_is_zero(p[0], p[1], p[2]) {
                r.degenerate.push(k);
            } else {
                proper.push(Tri {
                    k,
                    v: [a + 1, b + 1, c + 1],
                    p,
                });
            }
            valid.push((k, [a + 1, b + 1, c + 1]));
        }
    }
    let sides = |f: &[usize; 3]| [(f[0], f[1]), (f[1], f[2]), (f[2], f[0])];
    let und = || {
        valid
            .iter()
            .flat_map(|(k, f)| sides(f).map(|(u, v)| ((u.min(v), u.max(v)), *k)))
    };
    r.boundary = group(und(), |c| c == 1);
    r.non_manifold = group(und(), |c| c >= 3);
    r.misoriented = group(
        valid.iter().flat_map(|(k, f)| sides(f).map(|d| (d, *k))),
        |c| c >= 2,
    );
    r.self_intersections = self_intersections(&proper);
    let used: HashSet<&Index> = m.faces.iter().flatten().collect();
    r.isolated = (1..=n)
        .filter(|&i| !used.contains(&Index::N(i as u128)))
        .collect();
    r
}
