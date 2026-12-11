// SPDX-License-Identifier: GPL-3.0-or-later
//! A summary of a report for people and language models: the problems grouped the way one
//! would describe them (a hole, an unwelded seam, flipped faces, two parts that overlap), each
//! with a location in model coordinates.
//!
//! Not proved and not part of the Lean CLI's output: the verdicts and lists it starts from are
//! (they come from `check`, which matches the proved checker), but the grouping, the locations
//! and the wording are computed here, in floating point where only an approximate number is
//! shown (centres, sizes, volumes).

use crate::check::Report;
use crate::parse::Mesh;
use serde_json::{Value, json};
use std::collections::{BTreeMap, HashMap, HashSet};

/// At most this many numbers are listed per problem (the report has them all).
const LIST: usize = 30;

struct Dsu(Vec<usize>);

impl Dsu {
    fn new(n: usize) -> Self {
        Dsu((0..n).collect())
    }
    fn root(&mut self, mut i: usize) -> usize {
        while self.0[i] != i {
            self.0[i] = self.0[self.0[i]];
            i = self.0[i];
        }
        i
    }
    fn join(&mut self, a: usize, b: usize) {
        let (ra, rb) = (self.root(a), self.root(b));
        if ra != rb {
            self.0[ra] = rb;
        }
    }
}

type P = [f64; 3];

/// Numbers rounded for reading: 6 significant digits, no exponent when not needed.
fn num(x: f64) -> Value {
    if x == 0.0 || !x.is_finite() {
        return json!(0.0);
    }
    let s = format!("{x:.5e}");
    let v: f64 = s.parse().unwrap_or(x);
    json!(v)
}

fn pt(p: P) -> Value {
    Value::Array(p.iter().map(|&c| num(c)).collect())
}

fn show(v: &Value) -> String {
    match v {
        Value::Array(a) => format!(
            "({})",
            a.iter()
                .map(|x| x.to_string())
                .collect::<Vec<_>>()
                .join(", ")
        ),
        _ => v.to_string(),
    }
}

#[derive(Clone, Copy)]
struct Bbox {
    lo: P,
    hi: P,
}

impl Bbox {
    fn empty() -> Self {
        Bbox {
            lo: [f64::INFINITY; 3],
            hi: [f64::NEG_INFINITY; 3],
        }
    }
    fn add(&mut self, p: P) {
        for i in 0..3 {
            self.lo[i] = self.lo[i].min(p[i]);
            self.hi[i] = self.hi[i].max(p[i]);
        }
    }
    fn is_empty(&self) -> bool {
        self.lo[0] > self.hi[0]
    }
    fn centre(&self) -> P {
        [0, 1, 2].map(|i| self.lo[i] / 2.0 + self.hi[i] / 2.0)
    }
    fn json(&self) -> Value {
        if self.is_empty() {
            Value::Null
        } else {
            json!([pt(self.lo), pt(self.hi)])
        }
    }
}

fn sub(a: P, b: P) -> P {
    [a[0] - b[0], a[1] - b[1], a[2] - b[2]]
}

fn vol6(p: P, q: P, r: P) -> f64 {
    p[0] * (q[1] * r[2] - q[2] * r[1])
        + p[1] * (q[2] * r[0] - q[0] * r[2])
        + p[2] * (q[0] * r[1] - q[1] * r[0])
}

fn dist(a: P, b: P) -> f64 {
    let d = sub(a, b);
    (d[0] * d[0] + d[1] * d[1] + d[2] * d[2]).sqrt()
}

/// "1 face", "3 faces".
fn count(n: usize, one: &str, many: &str) -> String {
    format!("{n} {}", if n == 1 { one } else { many })
}

fn ids(xs: &[usize]) -> Value {
    json!(xs.iter().take(LIST).collect::<Vec<_>>())
}

fn list_text(xs: &[usize]) -> String {
    let shown: Vec<String> = xs.iter().take(LIST).map(|x| x.to_string()).collect();
    if xs.len() > LIST {
        format!("{}, … ({} in all)", shown.join(", "), xs.len())
    } else {
        shown.join(", ")
    }
}

/// Edges with the faces on them (positions in `valid`), as one sorted array of
/// `(edge, face)` instead of a map of lists.
struct EdgeTable(Vec<((u32, u32), u32)>);

impl EdgeTable {
    fn new(valid: &[(usize, [usize; 3])]) -> EdgeTable {
        let mut e = Vec::with_capacity(3 * valid.len());
        for (j, (_, f)) in valid.iter().enumerate() {
            for (u, v) in [(f[0], f[1]), (f[1], f[2]), (f[2], f[0])] {
                e.push(((u.min(v) as u32, u.max(v) as u32), j as u32));
            }
        }
        e.sort_unstable();
        EdgeTable(e)
    }
    /// The entries of each edge, edge by edge (faces in increasing order).
    fn groups(&self) -> impl Iterator<Item = &[((u32, u32), u32)]> {
        self.0.chunk_by(|a, b| a.0 == b.0)
    }
    /// The entries of edge `u`-`v`.
    fn faces(&self, u: usize, v: usize) -> &[((u32, u32), u32)] {
        let key = (u.min(v) as u32, u.max(v) as u32);
        let lo = self.0.partition_point(|x| x.0 < key);
        let hi = self.0.partition_point(|x| x.0 <= key);
        &self.0[lo..hi]
    }
}

/// Shells: the faces joined across shared edges, numbered from 1 (index 0 is unused).
struct Shells {
    /// The shell of each face of `valid`.
    of: Vec<usize>,
    n: usize,
    faces: Vec<usize>,
    volume: Vec<f64>,
    bbox: Vec<Bbox>,
    /// Some edge of the shell is not on exactly two faces.
    open: Vec<bool>,
}

/// What the parts of the summary share: the mesh, its report, the index-valid faces and their
/// edges and shells, and the problems found so far.
struct Summary<'a> {
    m: &'a Mesh,
    r: &'a Report,
    /// Whether messages name vertex / face / edge numbers.
    numbers: bool,
    /// The index-valid faces: face number and 1-based vertex numbers, by face number.
    valid: Vec<(usize, [usize; 3])>,
    edge_faces: EdgeTable,
    shells: Shells,
    problems: Vec<Value>,
}

impl<'a> Summary<'a> {
    fn new(m: &'a Mesh, r: &'a Report, numbers: bool) -> Summary<'a> {
        let n = m.vertices.len();
        let mut valid: Vec<(usize, [usize; 3])> = Vec::new();
        for (i, f) in m.faces.iter().enumerate() {
            let pos = f.map(|x| x.position(n));
            if let [Some(a), Some(b), Some(c)] = pos
                && a != b
                && b != c
                && a != c
            {
                valid.push((i + 1, [a + 1, b + 1, c + 1]));
            }
        }
        let edge_faces = EdgeTable::new(&valid);
        let mut s = Summary {
            m,
            r,
            numbers,
            valid,
            edge_faces,
            shells: Shells {
                of: Vec::new(),
                n: 0,
                faces: Vec::new(),
                volume: Vec::new(),
                bbox: Vec::new(),
                open: Vec::new(),
            },
            problems: Vec::new(),
        };
        s.shells = s.find_shells();
        s
    }

    fn find_shells(&self) -> Shells {
        let mut dsu = Dsu::new(self.valid.len());
        for fs in self.edge_faces.groups() {
            for w in fs.windows(2) {
                dsu.join(w[0].1 as usize, w[1].1 as usize);
            }
        }
        let mut of = vec![0usize; self.valid.len()];
        let mut ids: HashMap<usize, usize> = HashMap::new();
        for (j, s) in of.iter_mut().enumerate() {
            let root = dsu.root(j);
            let next = ids.len() + 1;
            *s = *ids.entry(root).or_insert(next);
        }
        let n = ids.len();
        let mut faces = vec![0usize; n + 1];
        let mut volume = vec![0.0f64; n + 1];
        let mut bbox = vec![Bbox::empty(); n + 1];
        let mut open = vec![false; n + 1];
        for (j, &s) in of.iter().enumerate() {
            let p = self.fpts(j);
            faces[s] += 1;
            volume[s] += vol6(p[0], p[1], p[2]) / 6.0;
            for q in p {
                bbox[s].add(q);
            }
        }
        for fs in self.edge_faces.groups() {
            if fs.len() != 2 {
                open[of[fs[0].1 as usize]] = true;
            }
        }
        Shells {
            of,
            n,
            faces,
            volume,
            bbox,
            open,
        }
    }

    /// ` (label 1, 2, …)` when messages name numbers.
    fn nums(&self, label: &str, xs: &[usize]) -> String {
        if self.numbers {
            format!(" ({label} {})", list_text(xs))
        } else {
            String::new()
        }
    }

    /// The position of vertex `i` (1-based).
    fn vpos(&self, i: usize) -> P {
        self.m.vertices[i - 1]
    }

    /// The position in `valid` of face `k`.
    fn face_index(&self, k: usize) -> Option<usize> {
        self.valid.binary_search_by_key(&k, |x| x.0).ok()
    }

    /// The corners of `valid[j]`.
    fn fpts(&self, j: usize) -> [P; 3] {
        self.valid[j].1.map(|i| self.vpos(i))
    }

    fn centre_of(&self, j: usize) -> P {
        let p = self.fpts(j);
        [0, 1, 2].map(|i| (p[0][i] + p[1][i] + p[2][i]) / 3.0)
    }

    fn face_box(&self, j: usize) -> Bbox {
        let mut b = Bbox::empty();
        for q in self.fpts(j) {
            b.add(q);
        }
        b
    }

    fn total_volume(&self) -> f64 {
        self.shells.volume.iter().sum()
    }

    fn add(&mut self, check: u32, kind: &str, message: String, extra: Value) {
        let mut o = json!({"check": check, "kind": kind, "message": message});
        if let (Value::Object(o), Value::Object(e)) = (&mut o, extra) {
            o.extend(e);
        }
        self.problems.push(o);
    }

    /// Check 1: vertex numbers.
    fn indices(&mut self) {
        let r = self.r;
        if !r.out_of_range.is_empty() {
            let message = format!(
                "{} a vertex that does not exist{}",
                count(r.out_of_range.len(), "face names", "faces name"),
                self.nums("faces", &r.out_of_range)
            );
            self.add(
                1,
                "missing_vertex",
                message,
                json!({"faces": ids(&r.out_of_range)}),
            );
        }
        if !r.repeated_index.is_empty() {
            let message = format!(
                "{} the same vertex twice (for STL: two corners at exactly the same position, a zero-length edge){}",
                count(r.repeated_index.len(), "face uses", "faces use"),
                self.nums("faces", &r.repeated_index)
            );
            self.add(
                1,
                "repeated_vertex",
                message,
                json!({"faces": ids(&r.repeated_index)}),
            );
        }
    }

    /// Check 2: degenerate faces.
    fn degenerate(&mut self) {
        let r = self.r;
        if r.degenerate.is_empty() {
            return;
        }
        let mut b = Bbox::empty();
        for k in &r.degenerate {
            if let Some(j) = self.face_index(*k) {
                for q in self.fpts(j) {
                    b.add(q);
                }
            }
        }
        let message = format!(
            "{} zero area (corners on one line) around {}{}",
            count(r.degenerate.len(), "face has", "faces have"),
            show(&pt(b.centre())),
            self.nums("faces", &r.degenerate)
        );
        self.add(
            2,
            "degenerate",
            message,
            json!({"faces": ids(&r.degenerate), "where": pt(b.centre()), "bbox": b.json()}),
        );
    }

    /// Check 3, open edges: loops, and seams where open edges lie on top of each other. The
    /// vertices on seams.
    fn open_edges(&mut self) -> HashSet<usize> {
        let r = self.r;
        let mut seam_vertices: HashSet<usize> = HashSet::new();
        if r.boundary.is_empty() {
            return seam_vertices;
        }
        let key = |p: P| p.map(|c| if c == 0.0 { 0u64 } else { c.to_bits() });
        let mut by_pos: HashMap<([u64; 3], [u64; 3]), usize> = HashMap::new();
        for e in &r.boundary {
            let (a, b) = (key(self.vpos(e.edge.0)), key(self.vpos(e.edge.1)));
            *by_pos
                .entry(if a <= b { (a, b) } else { (b, a) })
                .or_default() += 1;
        }
        let on_seam = |e: (usize, usize)| {
            let (a, b) = (key(self.vpos(e.0)), key(self.vpos(e.1)));
            by_pos[&if a <= b { (a, b) } else { (b, a) }] >= 2
        };
        // components of the open-edge graph
        let mut vid: HashMap<usize, usize> = HashMap::new();
        for e in &r.boundary {
            for v in [e.edge.0, e.edge.1] {
                let next = vid.len();
                vid.entry(v).or_insert(next);
            }
        }
        let mut d = Dsu::new(vid.len());
        for e in &r.boundary {
            d.join(vid[&e.edge.0], vid[&e.edge.1]);
        }
        let mut comps: BTreeMap<usize, Vec<(usize, usize)>> = BTreeMap::new();
        let mut order: HashMap<usize, usize> = HashMap::new();
        for e in &r.boundary {
            let root = d.root(vid[&e.edge.0]);
            let next = order.len();
            let id = *order.entry(root).or_insert(next);
            comps.entry(id).or_default().push(e.edge);
        }
        let (mut holes, mut seams) = (Vec::new(), Vec::new());
        for edges in comps.values() {
            let mut b = Bbox::empty();
            let mut length = 0.0;
            let mut verts: Vec<usize> = Vec::new();
            for &(u, v) in edges {
                b.add(self.vpos(u));
                b.add(self.vpos(v));
                length += dist(self.vpos(u), self.vpos(v));
                verts.push(u);
                verts.push(v);
            }
            verts.sort_unstable();
            verts.dedup();
            let item = (edges.len(), length, b, verts);
            if edges.iter().all(|&e| on_seam(e)) {
                seams.push(item);
            } else {
                holes.push(item);
            }
        }
        for (k, (edges, length, b, verts)) in holes.iter().enumerate() {
            let size = sub(b.hi, b.lo);
            let message = format!(
                "hole or open border {} of {}: a loop of {}, length {}, around {}, size {}{}",
                k + 1,
                holes.len(),
                count(*edges, "open edge", "open edges"),
                num(*length),
                show(&pt(b.centre())),
                show(&pt(size)),
                self.nums("vertices", verts)
            );
            self.add(
                3,
                "hole",
                message,
                json!({"open_edges": edges, "length": num(*length), "where": pt(b.centre()),
                       "bbox": b.json(), "vertices": ids(verts)}),
            );
        }
        if !seams.is_empty() {
            let mut b = Bbox::empty();
            let mut edges = 0;
            let mut verts: Vec<usize> = Vec::new();
            for (c, _, bb, vs) in &seams {
                seam_vertices.extend(vs);
                edges += c;
                b.add(bb.lo);
                b.add(bb.hi);
                verts.extend(vs);
            }
            let message = format!(
                "unwelded seam: the surface is cut along {} where two open borders lie exactly on top of \
                 each other (duplicate vertices at the same positions, not merged), around {}{}",
                count(edges, "edge", "edges"),
                show(&pt(b.centre())),
                self.nums("vertices", &verts)
            );
            self.add(
                3,
                "unwelded_seam",
                message,
                json!({"open_edges": edges, "where": pt(b.centre()), "bbox": b.json(), "vertices": ids(&verts)}),
            );
        }
        seam_vertices
    }

    /// Check 3, edges on three or more faces.
    fn non_manifold(&mut self) {
        let r = self.r;
        if r.non_manifold.is_empty() {
            return;
        }
        let mut b = Bbox::empty();
        let mut most = 0;
        for e in &r.non_manifold {
            b.add(self.vpos(e.edge.0));
            b.add(self.vpos(e.edge.1));
            most = most.max(e.faces.len());
        }
        let first: Vec<String> = r
            .non_manifold
            .iter()
            .take(LIST)
            .map(|e| format!("{}-{}", e.edge.0, e.edge.1))
            .collect();
        let message = format!(
            "{} by 3 or more faces (up to {}), around {}{}",
            count(r.non_manifold.len(), "edge is shared", "edges are shared"),
            most,
            show(&pt(b.centre())),
            if self.numbers {
                format!(" (edges {})", first.join(", "))
            } else {
                String::new()
            }
        );
        self.add(
            3,
            "non_manifold_edges",
            message,
            json!({"edges": r.non_manifold.len(), "where": pt(b.centre()), "bbox": b.json()}),
        );
    }

    /// Check 4: per shell, the faces wound against the majority.
    fn orientation(&mut self) {
        let r = self.r;
        if r.misoriented.is_empty() {
            return;
        }
        let valid = &self.valid;
        let mut parity: Vec<Option<bool>> = vec![None; valid.len()];
        let dir_has = |j: usize, u: usize, v: usize| {
            let f = valid[j].1;
            (f[0] == u && f[1] == v) || (f[1] == u && f[2] == v) || (f[2] == u && f[0] == v)
        };
        let mut flipped: Vec<usize> = Vec::new();
        for start in 0..valid.len() {
            if parity[start].is_some() {
                continue;
            }
            parity[start] = Some(false);
            let mut stack = vec![start];
            let mut comp = vec![start];
            while let Some(j) = stack.pop() {
                let f = valid[j].1;
                for (u, v) in [(f[0], f[1]), (f[1], f[2]), (f[2], f[0])] {
                    let fs = self.edge_faces.faces(u, v);
                    if fs.len() != 2 {
                        continue;
                    }
                    let (a, b) = (fs[0].1 as usize, fs[1].1 as usize);
                    let o = if a == j { b } else { a };
                    if parity[o].is_none() {
                        // consistent neighbours walk the edge the other way
                        let same = dir_has(o, u, v);
                        parity[o] = Some(parity[j].unwrap() ^ same);
                        stack.push(o);
                        comp.push(o);
                    }
                }
            }
            let odd: Vec<usize> = comp
                .iter()
                .copied()
                .filter(|&j| parity[j] == Some(true))
                .collect();
            if !odd.is_empty() {
                let minority: Vec<usize> = if 2 * odd.len() <= comp.len() {
                    odd
                } else {
                    comp.iter()
                        .copied()
                        .filter(|&j| parity[j] == Some(false))
                        .collect()
                };
                flipped.extend(minority.iter().map(|&j| valid[j].0));
            }
        }
        flipped.sort_unstable();
        let mut b = Bbox::empty();
        for k in &flipped {
            b.add(self.centre_of(self.face_index(*k).unwrap()));
        }
        if flipped.is_empty() {
            let message = format!(
                "{} the same way by two faces, and no consistent winding exists \
                 (a one-sided surface such as a Möbius strip, or edges shared by 3+ faces)",
                count(r.misoriented.len(), "edge is walked", "edges are walked")
            );
            self.add(4, "inconsistent_orientation", message, json!({}));
        } else {
            let message = format!(
                "{}, around {}{}",
                count(
                    flipped.len(),
                    "face is wound opposite to its neighbours",
                    "faces are wound opposite to their neighbours"
                ),
                show(&pt(b.centre())),
                self.nums("faces", &flipped)
            );
            self.add(
                4,
                "flipped_faces",
                message,
                json!({"faces": ids(&flipped), "count": flipped.len(), "where": pt(b.centre()), "bbox": b.json()}),
            );
        }
    }

    /// Check 6: one problem per pair of shells that meet, and per cluster of touching faces
    /// within one shell.
    fn self_intersections(&mut self, seam_vertices: &HashSet<usize>) {
        let r = self.r;
        if r.self_intersections.is_empty() {
            return;
        }
        let shell_of = &self.shells.of;
        let mut d = Dsu::new(self.valid.len());
        for &(a, b) in &r.self_intersections {
            let (i, j) = (self.face_index(a).unwrap(), self.face_index(b).unwrap());
            if shell_of[i] == shell_of[j] {
                d.join(i, j);
            }
        }
        // where: the faces of an intersecting pair meet inside both their boxes, so the union
        // of these overlaps bounds the intersection (closer than the faces' own boxes, which
        // for a large face span far beyond it)
        let mut clusters: BTreeMap<usize, (usize, Vec<usize>, Bbox)> = BTreeMap::new();
        let mut order: HashMap<(usize, usize), usize> = HashMap::new();
        for &(a, b) in &r.self_intersections {
            let (i, j) = (self.face_index(a).unwrap(), self.face_index(b).unwrap());
            let (si, sj) = (shell_of[i], shell_of[j]);
            // shells are numbered from 1, so (0, root) never equals a pair of shells
            let key = if si == sj {
                (0, d.root(i))
            } else {
                (si.min(sj), si.max(sj))
            };
            let next = order.len();
            let id = *order.entry(key).or_insert(next);
            let c = clusters.entry(id).or_insert((0, Vec::new(), Bbox::empty()));
            c.0 += 1;
            c.1.push(a);
            c.1.push(b);
            let (bi, bj) = (self.face_box(i), self.face_box(j));
            let mut lo = [0.0; 3];
            let mut hi = [0.0; 3];
            for k in 0..3 {
                lo[k] = bi.lo[k].max(bj.lo[k]);
                hi[k] = bi.hi[k].min(bj.hi[k]);
                // the summary's coordinates may be transformed (rounded) copies of the checked
                // ones, so the boxes may miss each other by a rounding error
                if lo[k] > hi[k] {
                    let m = lo[k] / 2.0 + hi[k] / 2.0;
                    lo[k] = m;
                    hi[k] = m;
                }
            }
            c.2.add(lo);
            c.2.add(hi);
        }
        let total = clusters.len();
        let sh = &self.shells;
        let shell_text = |s: usize| {
            format!(
                "shell {} has {} around {}",
                s,
                count(sh.faces[s], "face", "faces"),
                show(&pt(sh.bbox[s].centre()))
            )
        };
        let mut found = Vec::new();
        for (k, (pairs, mut faces, b)) in clusters.into_values().enumerate() {
            faces.sort_unstable();
            faces.dedup();
            let mut shells: Vec<usize> = Vec::new();
            for f in &faces {
                shells.push(shell_of[self.face_index(*f).unwrap()]);
            }
            shells.sort_unstable();
            shells.dedup();
            // parts that only meet along an unwelded seam touch there, which counts as intersecting
            let seam = !seam_vertices.is_empty()
                && faces.iter().all(|f| {
                    self.valid[self.face_index(*f).unwrap()]
                        .1
                        .iter()
                        .any(|v| seam_vertices.contains(v))
                });
            let (what, parts) = if shells.len() >= 2 {
                (
                    format!(
                        "separate parts (shells {} and {}) intersect each other",
                        shells[0], shells[1]
                    ),
                    format!("; {}, {}", shell_text(shells[0]), shell_text(shells[1])),
                )
            } else {
                (
                    format!("the surface of shell {} passes through itself", shells[0]),
                    String::new(),
                )
            };
            let hint = if seam {
                ", probably only where they touch along the unwelded seam (check 3)"
            } else if shells.len() >= 2 {
                "; if they are meant to be one solid, merge them (e.g. a Boolean union)"
            } else {
                ""
            };
            let message = format!(
                "intersection {} of {}: {} ({}), around {}{}{}{}",
                k + 1,
                total,
                what,
                count(pairs, "face pair", "face pairs"),
                show(&pt(b.centre())),
                parts,
                hint,
                self.nums("faces", &faces)
            );
            found.push((
                message,
                json!({"shells": shells, "pairs": pairs, "faces": ids(&faces),
                       "where": pt(b.centre()), "bbox": b.json()}),
            ));
        }
        for (message, extra) in found {
            self.add(6, "self_intersection", message, extra);
        }
    }

    /// Check 7: pinched vertices.
    fn pinched(&mut self) {
        let r = self.r;
        if r.pinched.is_empty() {
            return;
        }
        let places: Vec<String> = r
            .pinched
            .iter()
            .take(LIST)
            .map(|&v| {
                if self.numbers {
                    format!("vertex {} at {}", v, show(&pt(self.vpos(v))))
                } else {
                    format!("at {}", show(&pt(self.vpos(v))))
                }
            })
            .collect();
        let message = format!(
            "{} where the surface touches itself at a single point: {}",
            count(r.pinched.len(), "vertex", "vertices"),
            places.join("; ")
        );
        let places: Vec<Value> = r
            .pinched
            .iter()
            .take(LIST)
            .map(|&v| pt(self.vpos(v)))
            .collect();
        self.add(
            7,
            "pinched_vertex",
            message,
            json!({"vertices": ids(&r.pinched), "where": places}),
        );
    }

    /// Check 8: outward.
    fn outward(&mut self) {
        let r = self.r;
        if r.check8() || self.valid.is_empty() {
            return;
        }
        let total_volume = self.total_volume();
        let msg = if r.volume_sign < 0 {
            format!(
                "the mesh is inside out: its enclosed volume is negative ({}); the faces are wound \
                     clockwise seen from outside, so every normal points inward",
                num(total_volume)
            )
        } else {
            "the mesh encloses no volume (it is flat or double-sided)".to_string()
        };
        let msg = if r.check5() {
            msg
        } else {
            msg + "; the surface is not closed, so this is only indicative"
        };
        self.add(
            8,
            if r.volume_sign < 0 {
                "inside_out"
            } else {
                "no_volume"
            },
            msg,
            json!({"volume": num(total_volume)}),
        );
    }

    fn warnings(&self) -> Vec<Value> {
        let r = self.r;
        let sh = &self.shells;
        let nshells = sh.n;
        let mut warnings: Vec<Value> = Vec::new();
        if r.check5() && r.check8() {
            for s in 1..=nshells {
                if sh.volume[s] < 0.0 {
                    warnings.push(json!({"kind": "inverted_shell", "shell": s, "message": format!(
                        "shell {} ({} faces, around {}) encloses a negative volume ({}): it is inside out, \
                         unless it is meant as a cavity inside another shell",
                        s, sh.faces[s], show(&pt(sh.bbox[s].centre())), num(sh.volume[s]))}));
                }
            }
            // an outward shell inside another one's box may be a solid within a solid (hidden inside)
            let inside =
                |a: &Bbox, b: &Bbox| (0..3).all(|i| b.lo[i] <= a.lo[i] && a.hi[i] <= b.hi[i]);
            if nshells <= 2000 {
                for k in 1..=nshells {
                    let Some(j) = (1..=nshells).find(|&j| {
                        j != k
                            && sh.volume[k] > 0.0
                            && sh.volume[j] > 0.0
                            && inside(&sh.bbox[k], &sh.bbox[j])
                            && !inside(&sh.bbox[j], &sh.bbox[k])
                    }) else {
                        continue;
                    };
                    warnings.push(json!({"kind": "nested_shell", "shell": k, "within": j, "message": format!(
                        "shell {} ({} faces, around {}) lies within the bounding box of shell {}; if it is inside \
                         that solid it is hidden internal geometry (a solid within a solid, not a cavity: both face \
                         outward)",
                        k, sh.faces[k], show(&pt(sh.bbox[k].centre())), j)}));
                }
            }
        }
        if !r.isolated.is_empty() {
            warnings.push(json!({"kind": "isolated_vertices", "vertices": ids(&r.isolated), "message": format!(
                "{} to no face{}", count(r.isolated.len(), "vertex belongs", "vertices belong"), self.nums("vertices", &r.isolated))}));
        }
        if r.faces == 0 {
            warnings.push(json!({"kind": "no_faces", "message": "the mesh has no faces"}));
        }
        if let Some((n, true)) = r.max_pairs {
            warnings.push(
                json!({"kind": "pairs_truncated", "max_pairs": n, "message": format!(
                "only the first {n} intersecting face pairs were looked for and there are more: the \
                 self-intersections above are some of them, not all")}),
            );
        }
        warnings
    }

    fn json(self, warnings: Vec<Value>) -> Value {
        let r = self.r;
        let sh = &self.shells;
        let total_volume = self.total_volume();
        let mut bbox = Bbox::empty();
        for &p in &self.m.vertices {
            bbox.add(p);
        }
        let shells: Vec<Value> = (1..=sh.n)
            .map(|s| {
                json!({"shell": s, "faces": sh.faces[s], "closed": !sh.open[s],
                       "volume": if sh.open[s] { Value::Null } else { num(sh.volume[s]) }, "bbox": sh.bbox[s].json()})
            })
            .collect();
        let message = if r.ok() {
            format!(
                "OK: closed, outward-facing, no self-intersections ({}, volume {})",
                count(sh.n, "shell", "shells"),
                num(total_volume)
            )
        } else {
            format!("NG: {}", count(self.problems.len(), "problem", "problems"))
        };
        json!({
            "ok": r.ok(),
            "message": message,
            "mesh": {"vertices": r.vertices, "faces": r.faces, "shells": sh.n,
                     "bbox": bbox.json(), "volume": if r.check5() { num(total_volume) } else { Value::Null }},
            "shells": shells,
            "problems": self.problems,
            "warnings": warnings,
        })
    }
}

/// The summary of `r`, the report of `m`, as JSON:
/// `{"ok", "message", "mesh": {...}, "shells": [...], "problems": [...], "warnings": [...]}`.
/// Each problem: `{"check": 1..8, "kind", "message", "where": [x, y, z], "bbox", ...numbers}`.
/// Numbers of vertices and faces are 1-based, as in the report.
pub fn summarize(m: &Mesh, r: &Report) -> Value {
    summarize_with(m, r, true)
}

/// As `summarize`; with `numbers` false the messages name no vertex / face / edge numbers
/// (for callers whose own numbering differs, such as Blender's polygons), only places.
pub fn summarize_with(m: &Mesh, r: &Report, numbers: bool) -> Value {
    let mut s = Summary::new(m, r, numbers);
    s.indices();
    s.degenerate();
    let seam_vertices = s.open_edges();
    s.non_manifold();
    s.orientation();
    s.self_intersections(&seam_vertices);
    s.pinched();
    s.outward();
    let warnings = s.warnings();
    s.json(warnings)
}

/// The summary as plain text, one problem per line.
pub fn summary_text(s: &Value) -> String {
    let mut out = format!("{}\n", s["message"].as_str().unwrap_or(""));
    let m = &s["mesh"];
    let n = |k: &str| m[k].as_u64().unwrap_or(0) as usize;
    out += &format!(
        "mesh: {}, {}, {}",
        count(n("vertices"), "vertex", "vertices"),
        count(n("faces"), "face", "faces"),
        count(n("shells"), "shell", "shells")
    );
    if let Value::Array(b) = &m["bbox"] {
        out += &format!(", bounding box {} to {}", show(&b[0]), show(&b[1]));
    }
    out += &match &m["volume"] {
        Value::Null => ", volume undefined (not closed)\n".to_string(),
        v => format!(", volume {v}\n"),
    };
    if let Some(ps) = s["problems"].as_array() {
        for p in ps {
            out += &format!(
                "- [check {}] {}\n",
                p["check"],
                p["message"].as_str().unwrap_or("")
            );
        }
    }
    if let Some(ws) = s["warnings"].as_array() {
        for w in ws {
            out += &format!("- [warning] {}\n", w["message"].as_str().unwrap_or(""));
        }
    }
    out
}
