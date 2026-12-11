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

/// The summary of `r`, the report of `m`, as JSON:
/// `{"ok", "message", "mesh": {...}, "shells": [...], "problems": [...], "warnings": [...]}`.
/// Each problem: `{"check": 1..8, "kind", "message", "where": [x, y, z], "bbox", ...numbers}`.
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

/// Numbers of vertices and faces are 1-based, as in the report.
pub fn summarize(m: &Mesh, r: &Report) -> Value {
    summarize_with(m, r, true)
}

/// As `summarize`; with `numbers` false the messages name no vertex / face / edge numbers
/// (for callers whose own numbering differs, such as Blender's polygons), only places.
pub fn summarize_with(m: &Mesh, r: &Report, numbers: bool) -> Value {
    let nums = |label: &str, xs: &[usize]| {
        if numbers {
            format!(" ({label} {})", list_text(xs))
        } else {
            String::new()
        }
    };
    let n = m.vertices.len();
    let vpos = |i: usize| m.vertices[i - 1];
    // index-valid faces, 1-based vertex numbers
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
    // the position in `valid` of face `k` (`valid` is sorted by face number)
    let face_index = |k: usize| valid.binary_search_by_key(&k, |x| x.0).ok();
    let fpts = |j: usize| valid[j].1.map(vpos);
    let centre_of = |j: usize| {
        let p = fpts(j);
        [0, 1, 2].map(|i| (p[0][i] + p[1][i] + p[2][i]) / 3.0)
    };
    let edge_faces = EdgeTable::new(&valid);
    // shells: faces joined across shared edges
    let mut dsu = Dsu::new(valid.len());
    for fs in edge_faces.groups() {
        for w in fs.windows(2) {
            dsu.join(w[0].1 as usize, w[1].1 as usize);
        }
    }
    let mut shell_of = vec![0usize; valid.len()];
    let mut shell_ids: HashMap<usize, usize> = HashMap::new();
    for (j, s) in shell_of.iter_mut().enumerate() {
        let root = dsu.root(j);
        let next = shell_ids.len() + 1;
        *s = *shell_ids.entry(root).or_insert(next);
    }
    let nshells = shell_ids.len();
    let mut sh_faces = vec![0usize; nshells + 1];
    let mut sh_vol = vec![0.0f64; nshells + 1];
    let mut sh_box = vec![Bbox::empty(); nshells + 1];
    let mut sh_open = vec![false; nshells + 1];
    for (j, &s) in shell_of.iter().enumerate() {
        let p = fpts(j);
        sh_faces[s] += 1;
        sh_vol[s] += vol6(p[0], p[1], p[2]) / 6.0;
        for q in p {
            sh_box[s].add(q);
        }
    }
    for fs in edge_faces.groups() {
        if fs.len() != 2 {
            sh_open[shell_of[fs[0].1 as usize]] = true;
        }
    }
    let mut bbox = Bbox::empty();
    for &p in &m.vertices {
        bbox.add(p);
    }
    let total_volume: f64 = sh_vol.iter().sum();

    let mut problems: Vec<Value> = Vec::new();
    let mut warnings: Vec<Value> = Vec::new();
    let mut add = |check: u32, kind: &str, message: String, extra: Value| {
        let mut o = json!({"check": check, "kind": kind, "message": message});
        if let (Value::Object(o), Value::Object(e)) = (&mut o, extra) {
            o.extend(e);
        }
        problems.push(o);
    };

    // 1. vertex numbers
    if !r.out_of_range.is_empty() {
        add(
            1,
            "missing_vertex",
            format!(
                "{} a vertex that does not exist{}",
                count(r.out_of_range.len(), "face names", "faces name"),
                nums("faces", &r.out_of_range)
            ),
            json!({"faces": ids(&r.out_of_range)}),
        );
    }
    if !r.repeated_index.is_empty() {
        add(
            1,
            "repeated_vertex",
            format!(
                "{} the same vertex twice (for STL: two corners at exactly the same position, a zero-length edge){}",
                count(r.repeated_index.len(), "face uses", "faces use"),
                nums("faces", &r.repeated_index)
            ),
            json!({"faces": ids(&r.repeated_index)}),
        );
    }
    // 2. degenerate faces
    if !r.degenerate.is_empty() {
        let mut b = Bbox::empty();
        for k in &r.degenerate {
            if let Some(j) = face_index(*k) {
                for q in fpts(j) {
                    b.add(q);
                }
            }
        }
        add(
            2,
            "degenerate",
            format!(
                "{} zero area (corners on one line) around {}{}",
                count(r.degenerate.len(), "face has", "faces have"),
                show(&pt(b.centre())),
                nums("faces", &r.degenerate)
            ),
            json!({"faces": ids(&r.degenerate), "where": pt(b.centre()), "bbox": b.json()}),
        );
    }
    // 3. open edges: loops, and seams where open edges lie on top of each other
    let mut seam_vertices: HashSet<usize> = HashSet::new();
    if !r.boundary.is_empty() {
        let key = |p: P| p.map(|c| if c == 0.0 { 0u64 } else { c.to_bits() });
        let mut by_pos: HashMap<([u64; 3], [u64; 3]), usize> = HashMap::new();
        for e in &r.boundary {
            let (a, b) = (key(vpos(e.edge.0)), key(vpos(e.edge.1)));
            *by_pos
                .entry(if a <= b { (a, b) } else { (b, a) })
                .or_default() += 1;
        }
        let on_seam = |e: (usize, usize)| {
            let (a, b) = (key(vpos(e.0)), key(vpos(e.1)));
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
                b.add(vpos(u));
                b.add(vpos(v));
                length += dist(vpos(u), vpos(v));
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
        let count_ = count;
        for (k, (count, length, b, verts)) in holes.iter().enumerate() {
            let size = sub(b.hi, b.lo);
            add(
                3,
                "hole",
                format!(
                    "hole or open border {} of {}: a loop of {}, length {}, around {}, size {}{}",
                    k + 1,
                    holes.len(),
                    count_(*count, "open edge", "open edges"),
                    num(*length),
                    show(&pt(b.centre())),
                    show(&pt(size)),
                    nums("vertices", verts)
                ),
                json!({"open_edges": count, "length": num(*length), "where": pt(b.centre()),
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
            add(
                3,
                "unwelded_seam",
                format!(
                    "unwelded seam: the surface is cut along {} where two open borders lie exactly on top of \
                 each other (duplicate vertices at the same positions, not merged), around {}{}",
                    count(edges, "edge", "edges"),
                    show(&pt(b.centre())),
                    nums("vertices", &verts)
                ),
                json!({"open_edges": edges, "where": pt(b.centre()), "bbox": b.json(), "vertices": ids(&verts)}),
            );
        }
    }
    if !r.non_manifold.is_empty() {
        let mut b = Bbox::empty();
        let mut most = 0;
        for e in &r.non_manifold {
            b.add(vpos(e.edge.0));
            b.add(vpos(e.edge.1));
            most = most.max(e.faces.len());
        }
        let first: Vec<String> = r
            .non_manifold
            .iter()
            .take(LIST)
            .map(|e| format!("{}-{}", e.edge.0, e.edge.1))
            .collect();
        add(
            3,
            "non_manifold_edges",
            format!(
                "{} by 3 or more faces (up to {}), around {}{}",
                count(r.non_manifold.len(), "edge is shared", "edges are shared"),
                most,
                show(&pt(b.centre())),
                if numbers {
                    format!(" (edges {})", first.join(", "))
                } else {
                    String::new()
                }
            ),
            json!({"edges": r.non_manifold.len(), "where": pt(b.centre()), "bbox": b.json()}),
        );
    }
    // 4. orientation: per shell, the faces wound against the majority
    if !r.misoriented.is_empty() {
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
                    let fs = edge_faces.faces(u, v);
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
            b.add(centre_of(face_index(*k).unwrap()));
        }
        if flipped.is_empty() {
            add(
                4,
                "inconsistent_orientation",
                format!(
                    "{} the same way by two faces, and no consistent winding exists \
                 (a one-sided surface such as a Möbius strip, or edges shared by 3+ faces)",
                    count(r.misoriented.len(), "edge is walked", "edges are walked")
                ),
                json!({}),
            );
        } else {
            add(
                4,
                "flipped_faces",
                format!(
                    "{}, around {}{}",
                    count(
                        flipped.len(),
                        "face is wound opposite to its neighbours",
                        "faces are wound opposite to their neighbours"
                    ),
                    show(&pt(b.centre())),
                    nums("faces", &flipped)
                ),
                json!({"faces": ids(&flipped), "count": flipped.len(), "where": pt(b.centre()), "bbox": b.json()}),
            );
        }
    }
    // 6. self-intersections: one problem per pair of shells that meet, and per cluster of
    // touching faces within one shell
    if !r.self_intersections.is_empty() {
        let mut d = Dsu::new(valid.len());
        for &(a, b) in &r.self_intersections {
            let (i, j) = (face_index(a).unwrap(), face_index(b).unwrap());
            if shell_of[i] == shell_of[j] {
                d.join(i, j);
            }
        }
        // where: the faces of an intersecting pair meet inside both their boxes, so the union
        // of these overlaps bounds the intersection (closer than the faces' own boxes, which
        // for a large face span far beyond it)
        let face_box = |j: usize| {
            let mut b = Bbox::empty();
            for q in fpts(j) {
                b.add(q);
            }
            b
        };
        let mut clusters: BTreeMap<usize, (usize, Vec<usize>, Bbox)> = BTreeMap::new();
        let mut order: HashMap<(usize, usize), usize> = HashMap::new();
        for &(a, b) in &r.self_intersections {
            let (i, j) = (face_index(a).unwrap(), face_index(b).unwrap());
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
            let (bi, bj) = (face_box(i), face_box(j));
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
        let shell_text = |s: usize| {
            format!(
                "shell {} has {} around {}",
                s,
                count(sh_faces[s], "face", "faces"),
                show(&pt(sh_box[s].centre()))
            )
        };
        for (k, (pairs, mut faces, b)) in clusters.into_values().enumerate() {
            faces.sort_unstable();
            faces.dedup();
            let mut shells: Vec<usize> = Vec::new();
            for f in &faces {
                shells.push(shell_of[face_index(*f).unwrap()]);
            }
            shells.sort_unstable();
            shells.dedup();
            // parts that only meet along an unwelded seam touch there, which counts as intersecting
            let seam = !seam_vertices.is_empty()
                && faces.iter().all(|f| {
                    valid[face_index(*f).unwrap()]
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
            add(
                6,
                "self_intersection",
                format!(
                    "intersection {} of {}: {} ({}), around {}{}{}{}",
                    k + 1,
                    total,
                    what,
                    count(pairs, "face pair", "face pairs"),
                    show(&pt(b.centre())),
                    parts,
                    hint,
                    nums("faces", &faces)
                ),
                json!({"shells": shells, "pairs": pairs, "faces": ids(&faces),
                       "where": pt(b.centre()), "bbox": b.json()}),
            );
        }
    }
    // 7. pinched vertices
    if !r.pinched.is_empty() {
        let places: Vec<String> = r
            .pinched
            .iter()
            .take(LIST)
            .map(|&v| {
                if numbers {
                    format!("vertex {} at {}", v, show(&pt(vpos(v))))
                } else {
                    format!("at {}", show(&pt(vpos(v))))
                }
            })
            .collect();
        add(
            7,
            "pinched_vertex",
            format!(
                "{} where the surface touches itself at a single point: {}",
                count(r.pinched.len(), "vertex", "vertices"),
                places.join("; ")
            ),
            json!({"vertices": ids(&r.pinched),
                   "where": r.pinched.iter().take(LIST).map(|&v| pt(vpos(v))).collect::<Vec<_>>()}),
        );
    }
    // 8. outward
    let closed = r.check5();
    if !r.check8() && !valid.is_empty() {
        let msg = if r.volume_sign < 0 {
            format!(
                "the mesh is inside out: its enclosed volume is negative ({}); the faces are wound \
                     clockwise seen from outside, so every normal points inward",
                num(total_volume)
            )
        } else {
            "the mesh encloses no volume (it is flat or double-sided)".to_string()
        };
        let msg = if closed {
            msg
        } else {
            msg + "; the surface is not closed, so this is only indicative"
        };
        add(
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
    // warnings
    if closed && r.check8() {
        for s in 1..=nshells {
            if sh_vol[s] < 0.0 {
                warnings.push(json!({"kind": "inverted_shell", "shell": s, "message": format!(
                    "shell {} ({} faces, around {}) encloses a negative volume ({}): it is inside out, \
                     unless it is meant as a cavity inside another shell",
                    s, sh_faces[s], show(&pt(sh_box[s].centre())), num(sh_vol[s]))}));
            }
        }
        // an outward shell inside another one's box may be a solid within a solid (hidden inside)
        let inside = |a: &Bbox, b: &Bbox| (0..3).all(|i| b.lo[i] <= a.lo[i] && a.hi[i] <= b.hi[i]);
        if nshells <= 2000 {
            for k in 1..=nshells {
                let Some(j) = (1..=nshells).find(|&j| {
                    j != k
                        && sh_vol[k] > 0.0
                        && sh_vol[j] > 0.0
                        && inside(&sh_box[k], &sh_box[j])
                        && !inside(&sh_box[j], &sh_box[k])
                }) else {
                    continue;
                };
                warnings.push(json!({"kind": "nested_shell", "shell": k, "within": j, "message": format!(
                    "shell {} ({} faces, around {}) lies within the bounding box of shell {}; if it is inside \
                     that solid it is hidden internal geometry (a solid within a solid, not a cavity: both face \
                     outward)",
                    k, sh_faces[k], show(&pt(sh_box[k].centre())), j)}));
            }
        }
    }
    if !r.isolated.is_empty() {
        warnings.push(json!({"kind": "isolated_vertices", "vertices": ids(&r.isolated), "message": format!(
            "{} to no face{}", count(r.isolated.len(), "vertex belongs", "vertices belong"), nums("vertices", &r.isolated))}));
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

    let shells: Vec<Value> = (1..=nshells)
        .map(|s| {
            json!({"shell": s, "faces": sh_faces[s], "closed": !sh_open[s],
                        "volume": if sh_open[s] { Value::Null } else { num(sh_vol[s]) }, "bbox": sh_box[s].json()})
        })
        .collect();
    let message = if r.ok() {
        format!(
            "OK: closed, outward-facing, no self-intersections ({}, volume {})",
            count(nshells, "shell", "shells"),
            num(total_volume)
        )
    } else {
        format!("NG: {}", count(problems.len(), "problem", "problems"))
    };
    json!({
        "ok": r.ok(),
        "message": message,
        "mesh": {"vertices": r.vertices, "faces": r.faces, "shells": nshells,
                 "bbox": bbox.json(), "volume": if closed { num(total_volume) } else { Value::Null }},
        "shells": shells,
        "problems": problems,
        "warnings": warnings,
    })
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
