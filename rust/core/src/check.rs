//! The eight checks and the warnings, with the same results and order as `check` in
//! `lean/MeshCheck/Check/Checker.lean`.

use crate::exact::{cross_is_zero, volume_sign};
use crate::intersect::{Tri, self_intersections_upto};
use crate::parse::Mesh;
use serde_json::{Value, json};
use std::collections::HashMap;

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
    /// Vertices whose faces form two or more fans, in increasing order.
    pub pinched: Vec<usize>,
    /// Sign of six times the enclosed volume (check 8): 1, 0 or -1.
    pub volume_sign: i32,
    pub isolated: Vec<usize>,
    /// With a cap on check 6 (`check_capped`): the cap, and whether pairs were left out.
    pub max_pairs: Option<(usize, bool)>,
}

impl Report {
    fn self_intersection_json(&self) -> Value {
        let mut v = json!({"ok": self.check6(), "pairs": self.self_intersections
            .iter().map(|&(a, b)| json!([a, b])).collect::<Vec<_>>()});
        if let Some((_, more)) = self.max_pairs {
            v["truncated"] = json!(more);
        }
        v
    }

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
    pub fn check7(&self) -> bool {
        self.pinched.is_empty()
    }
    pub fn check8(&self) -> bool {
        self.volume_sign == 1
    }
    pub fn ok(&self) -> bool {
        self.check5() && self.check6() && self.check7() && self.check8()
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
                "self_intersection": self.self_intersection_json(),
                "pinched_vertices": {"ok": self.check7(), "vertices": self.pinched},
                "outward": {"ok": self.check8(), "volume_sign": self.volume_sign},
            },
            "warnings": {"isolated_vertices": self.isolated, "no_faces": self.faces == 0},
        })
    }
}

/// Runs of equal edges in sorted `(edge, face)` entries whose length `keep` accepts, with
/// their faces (sorted, as the entries are).
fn runs(sorted: &[((usize, usize), usize)], keep: impl Fn(usize) -> bool) -> Vec<EdgeFaces> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < sorted.len() {
        let mut j = i + 1;
        while j < sorted.len() && sorted[j].0 == sorted[i].0 {
            j += 1;
        }
        if keep(j - i) {
            out.push(EdgeFaces {
                edge: sorted[i].0,
                faces: sorted[i..j].iter().map(|x| x.1).collect(),
            });
        }
        i = j;
    }
    out
}

/// Edges (with their faces) that `keep` accepts by how many entries they have, sorted.
fn group(
    entries: impl Iterator<Item = ((usize, usize), usize)>,
    keep: impl Fn(usize) -> bool,
) -> Vec<EdgeFaces> {
    let mut v: Vec<_> = entries.collect();
    v.sort_unstable();
    runs(&v, keep)
}

/// Check 7: vertices around which the faces fall into two or more fans. Faces of a vertex
/// `v` are joined when they share another corner `w` (so the side `v`-`w`); the fan is one
/// piece when the other corners, linked by each face's two, form one connected graph.
fn pinched(n: usize, valid: &[(usize, [usize; 3])]) -> Vec<usize> {
    let mut fans: Vec<Vec<(usize, usize)>> = vec![Vec::new(); n + 1];
    for (_, [a, b, c]) in valid {
        fans[*a].push((*b, *c));
        fans[*b].push((*c, *a));
        fans[*c].push((*a, *b));
    }
    let mut out = Vec::new();
    let mut local: HashMap<usize, usize> = HashMap::new();
    let mut parent: Vec<usize> = Vec::new();
    fn root(parent: &mut [usize], mut i: usize) -> usize {
        while parent[i] != i {
            parent[i] = parent[parent[i]];
            i = parent[i];
        }
        i
    }
    for (v, fan) in fans.iter().enumerate() {
        if fan.len() < 2 {
            continue;
        }
        local.clear();
        parent.clear();
        let mut id = |w: usize, parent: &mut Vec<usize>| {
            *local.entry(w).or_insert_with(|| {
                parent.push(parent.len());
                parent.len() - 1
            })
        };
        for &(w1, w2) in fan {
            let (i, j) = (id(w1, &mut parent), id(w2, &mut parent));
            let (ri, rj) = (root(&mut parent, i), root(&mut parent, j));
            if ri != rj {
                parent[ri] = rj;
            }
        }
        let pieces = (0..parent.len())
            .filter(|&i| root(&mut parent, i) == i)
            .count();
        if pieces >= 2 {
            out.push(v);
        }
    }
    out
}

pub fn check(m: &Mesh) -> Report {
    check_upto(m, None)
}

/// `check` with at most `n` (≥ 1) pairs listed by check 6; `max_pairs` says whether more exist.
pub fn check_capped(m: &Mesh, n: usize) -> Report {
    check_upto(m, Some(n))
}

fn check_upto(m: &Mesh, cap: Option<usize>) -> Report {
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
    let mut und: Vec<_> = und().collect();
    und.sort_unstable();
    r.boundary = runs(&und, |c| c == 1);
    r.non_manifold = runs(&und, |c| c >= 3);
    drop(und);
    r.misoriented = group(
        valid.iter().flat_map(|(k, f)| sides(f).map(|d| (d, *k))),
        |c| c >= 2,
    );
    match cap {
        None => r.self_intersections = self_intersections_upto(&proper, usize::MAX),
        Some(n) => {
            let mut sis = self_intersections_upto(&proper, n.saturating_add(1));
            let more = sis.len() > n;
            sis.truncate(n);
            r.self_intersections = sis;
            r.max_pairs = Some((n, more));
        }
    }
    r.pinched = pinched(n, &valid);
    let tris: Vec<[[f64; 3]; 3]> = m
        .faces
        .iter()
        .filter_map(|f| {
            let pos = f.clone().map(|x| x.position(n));
            match pos {
                [Some(a), Some(b), Some(c)] => Some([m.vertices[a], m.vertices[b], m.vertices[c]]),
                _ => None,
            }
        })
        .collect();
    r.volume_sign = volume_sign(&tris);
    let mut used = vec![false; n];
    for i in m.faces.iter().flatten().filter_map(|x| x.position(n)) {
        used[i] = true;
    }
    r.isolated = (1..=n).filter(|&i| !used[i - 1]).collect();
    r
}
