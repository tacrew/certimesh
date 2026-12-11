// SPDX-License-Identifier: GPL-3.0-or-later
//! Check 6: pairs of proper faces that meet outside their shared part.
//!
//! Same answers as `lean/Certimesh/Check/Intersect.lean`, by a different route:
//!
//! 1. A bounding-volume tree gives every pair of proper faces whose bounding boxes overlap
//!    (closed boxes, compared exactly: min and max of doubles are exact).
//! 2. For each pair, try separating half-spaces whose signs are decided exactly (floating-point
//!    filter, then big integers): the plane of one face, and the vertical slabs through the
//!    sides of one face projected on a coordinate plane. A half-space that holds the reference
//!    face (≥ 0), has the other face's shared corners on its boundary or beyond (≤ 0) and its
//!    unshared corners strictly beyond (< 0) shows that the faces meet only in the hull of the
//!    shared corners, which is the shared part. Tried both ways round. For faces with exactly
//!    one shared vertex `v`, also: in a projection on a coordinate plane where neither face
//!    flattens, their angles at `v` do not overlap. Then the projections meet only at `v`,
//!    and since the projection is one-to-one on each face, so do the faces.
//!    Before all that, faces sharing exactly one vertex whose angles there point in clearly
//!    different directions (disjoint boxes around their directions on the unit sphere) are
//!    let go at once: this keeps a vertex with thousands of faces from costing a full test
//!    for every pair of them.
//! 3. Otherwise decide, per unshared corner `i` of the first face, the linear program of the
//!    Lean code (`λ, μ ≥ 0`, `Σλ = Σμ`, `Σλ·p = Σμ·q`, `λᵢ = 1`) exactly, by elimination with
//!    integer coefficients.

use crate::exact::{
    decompose, det3diff, det3diff_filter, orient2d, orient2d_filter, orient3d, orient3d_filter,
};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};

pub type P = [f64; 3];

/// A proper face: number (1-based), vertex numbers (1-based) and corner positions.
#[derive(Clone, Debug)]
pub struct Tri {
    pub k: usize,
    pub v: [usize; 3],
    pub p: [P; 3],
}

#[derive(Clone, Copy, Debug)]
struct Bx {
    lo: P,
    hi: P,
}

impl Bx {
    fn of(t: &Tri) -> Bx {
        let mut b = Bx {
            lo: t.p[0],
            hi: t.p[0],
        };
        for q in &t.p[1..] {
            b.add(&Bx { lo: *q, hi: *q });
        }
        b
    }
    fn add(&mut self, o: &Bx) {
        for a in 0..3 {
            self.lo[a] = self.lo[a].min(o.lo[a]);
            self.hi[a] = self.hi[a].max(o.hi[a]);
        }
    }
    fn overlaps(&self, o: &Bx) -> bool {
        (0..3).all(|a| self.lo[a] <= o.hi[a] && o.lo[a] <= self.hi[a])
    }
}

enum Node {
    Leaf(Vec<usize>),
    Inner(Bx, Box<Node>, Box<Node>),
}

fn build(boxes: &[Bx], mut ids: Vec<usize>) -> Node {
    if ids.len() <= 8 {
        return Node::Leaf(ids);
    }
    let mut b = boxes[ids[0]];
    for &i in &ids[1..] {
        b.add(&boxes[i]);
    }
    let ext = |a: usize| b.hi[a] - b.lo[a];
    let ax = if ext(1) <= ext(0) && ext(2) <= ext(0) {
        0
    } else if ext(2) <= ext(1) {
        1
    } else {
        2
    };
    let mid = ids.len() / 2;
    let key = |i: &usize| boxes[*i].lo[ax] + boxes[*i].hi[ax];
    ids.select_nth_unstable_by(mid, |a, b| key(a).total_cmp(&key(b)));
    let right = ids.split_off(mid);
    Node::Inner(
        b,
        Box::new(build(boxes, ids)),
        Box::new(build(boxes, right)),
    )
}

fn query(n: &Node, boxes: &[Bx], q: &Bx, out: &mut Vec<usize>) {
    match n {
        Node::Leaf(ids) => out.extend(ids.iter().filter(|&&i| q.overlaps(&boxes[i]))),
        Node::Inner(b, l, r) => {
            if q.overlaps(b) {
                query(l, boxes, q, out);
                query(r, boxes, q, out);
            }
        }
    }
}

/// A box around the directions, seen from corner `i` of a face, of the points of the face: the
/// unit vectors on the arc from `(a - v)/|a - v|` to `(b - v)/|b - v|`, with room for the arc's
/// bulge and for rounding. `None` when the differences are too large or too small to bound
/// safely (then nothing is concluded from it).
type DirBox = Option<([f64; 3], [f64; 3])>;

fn dir_box(t: &Tri, i: usize) -> DirBox {
    let v = t.p[i];
    let unit = |q: P| -> Option<[f64; 3]> {
        let d = [q[0] - v[0], q[1] - v[1], q[2] - v[2]];
        let m = d.iter().fold(0.0f64, |m, x| m.max(x.abs()));
        // finite, and large enough that rounding a - v lost no relative precision
        if !m.is_finite() || m < f64::powi(2.0, -1000) {
            return None;
        }
        let s = d.map(|x| x / m);
        let n = (s[0] * s[0] + s[1] * s[1] + s[2] * s[2]).sqrt();
        Some(s.map(|x| x / n))
    };
    let (a, b) = (unit(t.p[(i + 1) % 3])?, unit(t.p[(i + 2) % 3])?);
    // the arc leaves the chord by at most 1 - cos(θ/2) ≤ |a - b|²/4 (chord |a - b| = 2 sin(θ/2))
    let c2 = (0..3).map(|k| (a[k] - b[k]) * (a[k] - b[k])).sum::<f64>();
    let pad = c2 / 4.0 * 1.001 + 1e-9;
    let lo = [0, 1, 2].map(|k| a[k].min(b[k]) - pad);
    let hi = [0, 1, 2].map(|k| a[k].max(b[k]) + pad);
    Some((lo, hi))
}

/// Faces that share exactly one vertex meet elsewhere only if their angles at that vertex
/// overlap: a common point `p ≠ v` gives the direction `(p - v)/|p - v|` in both. So disjoint
/// direction boxes show that they do not intersect. Only a quick way out; never says "meet".
/// The boxes are worked out for the pair (kept for every face they took 168 bytes a face,
/// a third of the memory).
fn dirs_apart(t: &Tri, u: &Tri) -> bool {
    let mut shared = None;
    for (i, &a) in t.v.iter().enumerate() {
        for (j, &b) in u.v.iter().enumerate() {
            if a == b {
                if shared.is_some() {
                    return false;
                }
                shared = Some((i, j));
            }
        }
    }
    let Some((i, j)) = shared else { return false };
    let (Some((lt, ht)), Some((lu, hu))) = (dir_box(t, i), dir_box(u, j)) else {
        return false;
    };
    (0..3).any(|k| ht[k] < lu[k] || hu[k] < lt[k])
}

/// A face as its number and its corners' numbers (1-based), in 16 bytes: the corners'
/// positions are looked up only when a pair is tested (a `Tri` for every face took 104 bytes).
pub type Face = (u32, [u32; 3]);

fn tri(verts: &[P], f: &Face) -> Tri {
    Tri {
        k: f.0 as usize,
        v: f.1.map(|x| x as usize),
        p: f.1.map(|x| verts[x as usize - 1]),
    }
}

/// The first `limit` pairs of `self_intersections` (sorted), without looking for the rest:
/// the faces are taken in order (`tris` is sorted by number), each one's pairs sorted. Runs on
/// all cores: pieces of faces in order, each piece's pairs kept in its place; with a limit,
/// the first pieces are small and grow, and no more are started once enough pairs are found.
pub fn self_intersections_upto(verts: &[P], tris: &[Face], limit: usize) -> Vec<(usize, usize)> {
    let boxes: Vec<Bx> = tris.iter().map(|f| Bx::of(&tri(verts, f))).collect();
    let tree = build(&boxes, (0..tris.len()).collect());
    // the pairs of faces `from..to`, in order
    let pairs = |from: usize, to: usize| {
        let mut out = Vec::new();
        let mut cand = Vec::new();
        let mut mine = Vec::new();
        for (i, f) in tris.iter().enumerate().take(to).skip(from) {
            let t = tri(verts, f);
            cand.clear();
            query(&tree, &boxes, &boxes[i], &mut cand);
            mine.clear();
            for &j in &cand {
                if f.0 >= tris[j].0 {
                    continue;
                }
                let u = tri(verts, &tris[j]);
                if !dirs_apart(&t, &u) && intersects(&t, &u) {
                    mine.push(u.k);
                }
            }
            mine.sort_unstable();
            out.extend(mine.iter().map(|&k| (t.k, k)));
        }
        out
    };
    let mut out = Vec::new();
    let (mut from, mut size) = (
        0,
        if limit == usize::MAX {
            tris.len()
        } else {
            4096
        },
    );
    while from < tris.len() && out.len() < limit {
        let to = tris.len().min(from + size);
        out.extend(in_pieces(from, to, 256, &pairs));
        from = to;
        size = size.saturating_mul(2);
    }
    out.truncate(limit);
    out
}

/// `f(from, to)` over `from..to` in pieces of `piece`, on all cores, concatenated in order.
fn in_pieces<T: Send>(
    from: usize,
    to: usize,
    piece: usize,
    f: &(impl Fn(usize, usize) -> Vec<T> + Sync),
) -> Vec<T> {
    let n = (to - from).div_ceil(piece);
    let threads = std::thread::available_parallelism()
        .map_or(1, |x| x.get())
        .min(n);
    if threads <= 1 {
        return f(from, to);
    }
    let next = std::sync::atomic::AtomicUsize::new(0);
    let mut done: Vec<(usize, Vec<T>)> = std::thread::scope(|s| {
        let workers: Vec<_> = (0..threads)
            .map(|_| {
                s.spawn(|| {
                    let mut mine = Vec::new();
                    loop {
                        let k = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if k >= n {
                            break mine;
                        }
                        let a = from + k * piece;
                        mine.push((k, f(a, to.min(a + piece))));
                    }
                })
            })
            .collect();
        workers
            .into_iter()
            .flat_map(|w| w.join().expect("a worker panicked"))
            .collect()
    });
    done.sort_unstable_by_key(|d| d.0);
    done.into_iter().flat_map(|d| d.1).collect()
}

fn shared(a: &Tri, b: &Tri) -> [bool; 3] {
    a.v.map(|i| b.v.contains(&i))
}

/// For `t`, `u` with no shared vertex: when the floating-point filter tells every corner's
/// side of the other's plane, and all of one face's corners are strictly on one side, they are
/// apart; when each has corners strictly on both sides (so none on the other plane), whether
/// they meet, by Guigue and Devillers' test: each face cuts the line where the planes meet in
/// a segment, and the faces meet when the segments overlap, which two exact signs tell.
/// Otherwise `None`.
fn straddle_meets(t: &Tri, u: &Tri) -> Option<bool> {
    // the bracket [a, b, c, d] = det[a - d, b - d, c - d] of the paper
    let br = |a: P, b: P, c: P, d: P| -orient3d(a, b, c, d);
    // the corners' sides by the floating-point filter alone: when it cannot tell one (a corner
    // on or very near the other plane, as on flat parts of a model) the other tests decide,
    // most often without exact arithmetic
    let side = |a: P, b: P, c: P, d: P| orient3d_filter(a, b, c, d).map(|s| -s);
    let dp = [0, 1, 2].map(|i| side(u.p[0], u.p[1], u.p[2], t.p[i]));
    let dq = [0, 1, 2].map(|i| side(t.p[0], t.p[1], t.p[2], u.p[i]));
    if dp.contains(&None) || dq.contains(&None) {
        return None;
    }
    let (dp, dq) = (dp.map(Option::unwrap), dq.map(Option::unwrap));
    // all corners of one strictly on one side of the other's plane: apart
    let one_side = |d: [i32; 3]| d[0] != 0 && d[0] == d[1] && d[1] == d[2];
    if one_side(dp) || one_side(dq) {
        return Some(false);
    }
    // the corner alone on its side, if every corner is off the plane and the sides differ
    let lone = |d: [i32; 3]| {
        if d.contains(&0) || (d[0] == d[1] && d[1] == d[2]) {
            None
        } else {
            (0..3).find(|&i| d[(i + 1) % 3] == d[(i + 2) % 3])
        }
    };
    let (i, j) = (lone(dp)?, lone(dq)?);
    let (p1, mut p2, mut p3) = (t.p[i], t.p[(i + 1) % 3], t.p[(i + 2) % 3]);
    let (q1, mut q2, mut q3) = (u.p[j], u.p[(j + 1) % 3], u.p[(j + 2) % 3]);
    if dp[i] < 0 {
        std::mem::swap(&mut q2, &mut q3); // p1 on the positive side of u
    }
    if dq[j] < 0 {
        std::mem::swap(&mut p2, &mut p3); // q1 on the positive side of t
    }
    Some(br(p1, p2, q1, q2) <= 0 && br(p1, p3, q3, q1) <= 0)
}

/// The closed segments `a b` and `c d` of a plane meet.
fn segments_meet_2d(a: [f64; 2], b: [f64; 2], c: [f64; 2], d: [f64; 2]) -> bool {
    let (o1, o2) = (orient2d(a, b, c), orient2d(a, b, d));
    let (o3, o4) = (orient2d(c, d, a), orient2d(c, d, b));
    if o1 == 0 && o2 == 0 {
        // on one line: the coordinates' ranges overlap in both axes
        return (0..2)
            .all(|i| a[i].min(b[i]) <= c[i].max(d[i]) && c[i].min(d[i]) <= a[i].max(b[i]));
    }
    o1 * o2 <= 0 && o3 * o4 <= 0
}

/// The closed segment `a b` meets the closed (proper) triangle `t`.
fn segment_meets_triangle(a: P, b: P, t: &Tri) -> bool {
    let [v0, v1, v2] = t.p;
    let (sa, sb) = (orient3d(v0, v1, v2, a), orient3d(v0, v1, v2, b));
    if sa * sb > 0 {
        return false;
    }
    if sa != 0 || sb != 0 {
        // the segment's line crosses the plane once, within the segment: at a point of the
        // closed triangle when the line passes no side of it on the wrong hand
        let s = [
            orient3d(a, b, v0, v1),
            orient3d(a, b, v1, v2),
            orient3d(a, b, v2, v0),
        ];
        return !(s.contains(&1) && s.contains(&-1));
    }
    // in the triangle's plane: drop a coordinate along which the triangle stays proper (the
    // projection is then one-to-one on the plane, so it keeps meeting and not meeting)
    let drop = |x: P, k: usize| [x[(k + 1) % 3], x[(k + 2) % 3]];
    let k = (0..3)
        .find(|&k| orient2d(drop(v0, k), drop(v1, k), drop(v2, k)) != 0)
        .expect("a proper triangle");
    let (a, b) = (drop(a, k), drop(b, k));
    let w = [drop(v0, k), drop(v1, k), drop(v2, k)];
    let o = [
        orient2d(w[0], w[1], a),
        orient2d(w[1], w[2], a),
        orient2d(w[2], w[0], a),
    ];
    (!(o.contains(&1) && o.contains(&-1)))
        || (0..3).any(|i| segments_meet_2d(a, b, w[i], w[(i + 1) % 3]))
}

/// With exactly one shared vertex (`st`, `su` as from `shared`): the side of `t` opposite it
/// meets `u`, or the side of `u` opposite it meets `t`. Then they meet outside the shared
/// vertex; when not, they may still (the caller goes on).
fn one_shared_meet(t: &Tri, st: &[bool; 3], u: &Tri, su: &[bool; 3]) -> bool {
    let opposite = |a: &Tri, sa: &[bool; 3]| {
        let i = (0..3).find(|&i| sa[i]).expect("one shared vertex");
        (a.p[(i + 1) % 3], a.p[(i + 2) % 3])
    };
    let (a, b) = opposite(t, st);
    let (c, d) = opposite(u, su);
    segment_meets_triangle(a, b, u) || segment_meets_triangle(c, d, t)
}

/// Proper `t` and `u` with no shared vertex number meet (anywhere, closed triangles): then
/// some side of one meets the other. (Where they meet is convex; an end of it lies on the
/// boundary of one of them, or, in one plane, a corner of one lies in the other.)
fn disjoint_meet(t: &Tri, u: &Tri) -> bool {
    (0..3).any(|i| segment_meets_triangle(t.p[i], t.p[(i + 1) % 3], u))
        || (0..3).any(|i| segment_meets_triangle(u.p[i], u.p[(i + 1) % 3], t))
}

/// `t` and `u` (proper, distinct numbers) meet at a point outside their shared part.
pub fn intersects(t: &Tri, u: &Tri) -> bool {
    let st = shared(t, u);
    let su = shared(u, t);
    // a shared corner is on the other's plane (sign 0, which only exact arithmetic tells):
    // that test cannot answer then
    if !st.contains(&true)
        && let Some(m) = straddle_meets(t, u)
    {
        return m;
    }
    // cheap first: floating-point filters only
    if plane_apart(t, &st, u, false)
        || plane_apart(u, &su, t, false)
        || slabs_apart(t, &st, u, false)
        || slabs_apart(u, &su, t, false)
        || cones_apart(t, &st, u, false)
        || edges_apart(t, &st, u, false)
    {
        return false;
    }
    // no shared vertex: the side tests decide, exactly, both ways
    if !st.contains(&true) {
        return disjoint_meet(t, u);
    }
    // one shared vertex: the side of either face opposite it holds no point of the shared
    // part (a proper face's side misses its opposite corner), so meeting the other face there
    // is meeting outside it; the common way faces around one vertex cross, and cheap
    if st.iter().filter(|&&x| x).count() == 1 && one_shared_meet(t, &st, u, &su) {
        return true;
    }
    // then the separations with exact signs, then the linear program
    if plane_apart(t, &st, u, true)
        || plane_apart(u, &su, t, true)
        || slabs_apart(t, &st, u, true)
        || slabs_apart(u, &su, t, true)
        || cones_apart(t, &st, u, true)
        || edges_apart(t, &st, u, true)
    {
        return false;
    }
    (0..3).any(|i| !st[i] && lp_feasible(t, u, i))
}

/// Separating half-spaces as in the module comment, holding `b`, with `a`'s corners beyond.
/// With `exact` false, signs the floating-point filter cannot tell count as 0 (no answer).
/// The plane of `b`: every unshared corner of `a` strictly on one side (shared corners are
/// corners of `b`, so exactly on the plane).
fn plane_apart(a: &Tri, sa: &[bool; 3], b: &Tri, exact: bool) -> bool {
    let o3 = |d: P| {
        if exact {
            orient3d(b.p[0], b.p[1], b.p[2], d)
        } else {
            orient3d_filter(b.p[0], b.p[1], b.p[2], d).unwrap_or(0)
        }
    };
    let mut side = 0;
    for i in (0..3).filter(|&i| !sa[i]) {
        let x = o3(a.p[i]);
        if x == 0 || (side != 0 && x != side) {
            return false;
        }
        side = x;
    }
    side != 0
}

/// The vertical slabs through the sides of `b`, projected along each axis.
fn slabs_apart(a: &Tri, sa: &[bool; 3], b: &Tri, exact: bool) -> bool {
    let o2 = |x, y, z| o2(x, y, z, exact);
    for drop in 0..3 {
        let pr = |p: &P| project(drop, p);
        let bp = b.p.map(|p| pr(&p));
        let w = match o2(bp[0], bp[1], bp[2]) {
            Some(w) if w != 0 => w,
            _ => continue,
        };
        for e in 0..3 {
            let (u, v) = (bp[e], bp[(e + 1) % 3]);
            // b is on side w (its third corner); a's corners must be on side -w
            if (0..3).all(|i| match o2(u, v, pr(&a.p[i])) {
                Some(x) if sa[i] => x * w <= 0,
                Some(x) => x * w < 0,
                None => false,
            }) {
                return true;
            }
        }
    }
    false
}

/// Planes parallel to a side of `a` and a side of `b` (normal `e × f`): every corner of `b` on
/// one side, `a`'s shared corners on the plane or beyond and its unshared corners strictly
/// beyond, with the plane through `b`'s nearest corner. With the planes of the faces and their
/// sides, these directions separate any two triangles that do not meet; skew sides (long
/// twisted faces, as a screw modifier makes) need them.
fn edges_apart(a: &Tri, sa: &[bool; 3], b: &Tri, exact: bool) -> bool {
    for i in 0..3 {
        let e = [a.p[i], a.p[(i + 1) % 3]];
        for k in 0..3 {
            let f = [b.p[k], b.p[(k + 1) % 3]];
            // s[x][z] = sign of y · (z - x), y = e × f, for corners x of a and z of b
            let mut s = [[0i32; 3]; 3];
            let mut known = true;
            'fill: for x in 0..3 {
                for z in 0..3 {
                    s[x][z] = if a.p[x] == b.p[z] {
                        0
                    } else if exact {
                        det3diff(e, f, [a.p[x], b.p[z]])
                    } else {
                        match det3diff_filter(e, f, [a.p[x], b.p[z]]) {
                            Some(v) => v,
                            None => {
                                known = false;
                                break 'fill;
                            }
                        }
                    };
                }
            }
            if !known {
                continue;
            }
            for w in [1, -1] {
                if (0..3).all(|x| {
                    (0..3).all(|z| {
                        if sa[x] {
                            s[x][z] * w >= 0
                        } else {
                            s[x][z] * w > 0
                        }
                    })
                }) {
                    return true;
                }
            }
        }
    }
    false
}

/// Sign of `orient2d`, or `None` when only the filter is asked and it cannot tell. A point at
/// either end of the line is exactly on it.
fn o2(x: [f64; 2], y: [f64; 2], z: [f64; 2], exact: bool) -> Option<i32> {
    if z == x || z == y {
        Some(0)
    } else if exact {
        Some(orient2d(x, y, z))
    } else {
        orient2d_filter(x, y, z)
    }
}

fn project(drop: usize, p: &P) -> [f64; 2] {
    match drop {
        0 => [p[1], p[2]],
        1 => [p[2], p[0]],
        _ => [p[0], p[1]],
    }
}

/// `t` and `u` share exactly one vertex, and in some projection on a coordinate plane in
/// which neither face flattens, their angles at that vertex meet only in the vertex.
fn cones_apart(t: &Tri, st: &[bool; 3], u: &Tri, exact: bool) -> bool {
    if st.iter().filter(|&&x| x).count() != 1 {
        return false;
    }
    let i = st.iter().position(|&x| x).unwrap();
    let j = u.v.iter().position(|&x| x == t.v[i]).unwrap();
    for drop in 0..3 {
        let v = project(drop, &t.p[i]);
        let (a, b) = (
            project(drop, &t.p[(i + 1) % 3]),
            project(drop, &t.p[(i + 2) % 3]),
        );
        let (c, d) = (
            project(drop, &u.p[(j + 1) % 3]),
            project(drop, &u.p[(j + 2) % 3]),
        );
        let (Some(wt), Some(wu)) = (o2(v, a, b, exact), o2(v, c, d, exact)) else {
            continue;
        };
        if wt == 0 || wu == 0 {
            continue;
        }
        // r in the closed angle from p to q (turning by s): Some(true/false), or None
        let inside = |p, q, s: i32, r| -> Option<bool> {
            Some(o2(v, p, r, exact)? * s >= 0 && o2(v, r, q, exact)? * s >= 0)
        };
        let apart = [
            inside(a, b, wt, c),
            inside(a, b, wt, d),
            inside(c, d, wu, a),
            inside(c, d, wu, b),
        ];
        if apart.iter().all(|&x| x == Some(false)) {
            return true;
        }
    }
    false
}

/// `Σ a_j x_j + b (= 0 | ≥ 0)` with integer coefficients.
#[derive(Clone, Debug)]
struct Lin {
    a: [BigInt; 6],
    b: BigInt,
    eq: bool,
}

impl Lin {
    /// `s·self + t·o`, divided by the gcd of the coefficients (`s, t` > 0 for inequalities).
    fn comb(&self, s: &BigInt, o: &Lin, t: &BigInt, eq: bool) -> Lin {
        let a: [BigInt; 6] = std::array::from_fn(|j| s * &self.a[j] + t * &o.a[j]);
        let b = s * &self.b + t * &o.b;
        let g = a.iter().fold(b.abs(), |g, x| g.gcd(x));
        if g.is_zero() || g.is_one() {
            Lin { a, b, eq }
        } else {
            Lin {
                a: a.map(|x| x / &g),
                b: b / &g,
                eq,
            }
        }
    }
}

/// Some `x ∈ ℚ⁶` satisfies all constraints (Fourier–Motzkin with substitution).
fn feasible(mut cs: Vec<Lin>) -> bool {
    for k in 0..6 {
        if let Some(pos) = cs.iter().position(|c| c.eq && !c.a[k].is_zero()) {
            let mut e = cs.swap_remove(pos);
            if e.a[k].is_negative() {
                e.a.iter_mut().for_each(|x| *x = -&*x);
                e.b = -&e.b;
            }
            // c ← e.a[k]·c − c.a[k]·e : e.a[k] > 0 keeps the kind of c
            cs = cs
                .iter()
                .map(|c| c.comb(&e.a[k], &e, &-&c.a[k], c.eq))
                .collect();
        } else {
            let (mut keep, mut pos, mut neg) = (Vec::new(), Vec::new(), Vec::new());
            for c in cs {
                if c.eq || c.a[k].is_zero() {
                    keep.push(c);
                } else if c.a[k].is_positive() {
                    pos.push(c);
                } else {
                    neg.push(c);
                }
            }
            for p in &pos {
                for q in &neg {
                    keep.push(p.comb(&-&q.a[k], q, &p.a[k], false));
                }
            }
            cs = keep;
        }
    }
    cs.iter().all(|c| {
        if c.eq {
            c.b.is_zero()
        } else {
            !c.b.is_negative()
        }
    })
}

/// The linear program for corner `i` of `t`, with all 18 coordinates scaled to integers.
fn lp_feasible(t: &Tri, u: &Tri, i: usize) -> bool {
    let vals: Vec<(i64, i32)> =
        t.p.iter()
            .chain(u.p.iter())
            .flatten()
            .map(|&x| decompose(x))
            .collect();
    let emin = vals
        .iter()
        .filter(|p| p.0 != 0)
        .map(|p| p.1)
        .min()
        .unwrap_or(0);
    let n: Vec<BigInt> = vals
        .iter()
        .map(|&(m, e)| BigInt::from(m) << (e - emin).max(0) as usize)
        .collect();
    // n[3*c + axis], c = 0..2 corners of t, 3..5 corners of u
    let z = || BigInt::zero();
    let unit = |j: usize| -> [BigInt; 6] {
        std::array::from_fn(|l| if l == j { BigInt::one() } else { z() })
    };
    let mut cs: Vec<Lin> = (0..6)
        .map(|j| Lin {
            a: unit(j),
            b: z(),
            eq: false,
        })
        .collect();
    cs.push(Lin {
        a: std::array::from_fn(|l| if l < 3 { BigInt::one() } else { -BigInt::one() }),
        b: z(),
        eq: true,
    });
    for axis in 0..3 {
        cs.push(Lin {
            a: std::array::from_fn(|l| {
                let v = &n[3 * l + axis];
                if l < 3 { v.clone() } else { -v }
            }),
            b: z(),
            eq: true,
        });
    }
    cs.push(Lin {
        a: unit(i),
        b: -BigInt::one(),
        eq: true,
    });
    feasible(cs)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::exact::cross_is_zero;

    /// `intersects` without the straddling shortcut: the linear programs alone.
    fn general(t: &Tri, u: &Tri) -> bool {
        let st = shared(t, u);
        (0..3).any(|i| !st[i] && lp_feasible(t, u, i))
    }

    /// The one-shared-vertex shortcut says "meet" only when the linear program does, and
    /// often: fans of faces around a vertex, in one plane and not.
    #[test]
    fn one_shared_meet_is_sound() {
        let mut seed = 4242u64;
        let mut rnd = |k: u64| {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            ((seed >> 33) % k) as f64
        };
        let (mut said, mut met, mut n_pairs) = (0, 0, 0);
        for n in 0..200000 {
            let k = [3, 4, 9][n % 3];
            let planar = n % 4 == 0;
            let mut pt = || [rnd(k), rnd(k), if planar { 0.0 } else { rnd(k) }];
            let v = pt();
            let (j, l) = ((n / 7) % 3, (n / 21) % 3);
            let mut tp = [pt(), pt(), pt()];
            let mut up = [pt(), pt(), pt()];
            tp[j] = v;
            up[l] = v;
            let mut tv = [1, 2, 3];
            let mut uv = [4, 5, 6];
            tv[j] = 9;
            uv[l] = 9;
            let t = Tri { k: 1, v: tv, p: tp };
            let u = Tri { k: 2, v: uv, p: up };
            if cross_is_zero(t.p[0], t.p[1], t.p[2]) || cross_is_zero(u.p[0], u.p[1], u.p[2]) {
                continue;
            }
            let (st, su) = (shared(&t, &u), shared(&u, &t));
            let g = general(&t, &u);
            n_pairs += 1;
            met += g as usize;
            if one_shared_meet(&t, &st, &u, &su) {
                assert!(g, "{:?} {:?}", t.p, u.p);
                said += 1;
            }
            assert_eq!(intersects(&t, &u), g, "{:?} {:?}", t.p, u.p);
        }
        assert!(
            n_pairs > 100000 && said > met / 2 && met < n_pairs,
            "{n_pairs} {met} {said}"
        );
    }

    #[test]
    fn straddle_agrees_with_lp() {
        let mut seed = 12345u64;
        let mut rnd = |k: u64| {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            ((seed >> 33) % k) as f64
        };
        let (mut decided, mut met) = (0, 0);
        for n in 0..100000 {
            // small integer grids make touching (zero signs in the overlap test) common
            let k = if n % 2 == 0 { 5 } else { 40 };
            let mut pt = || [rnd(k), rnd(k), rnd(k)];
            let t = Tri {
                k: 1,
                v: [1, 2, 3],
                p: [pt(), pt(), pt()],
            };
            let u = Tri {
                k: 2,
                v: [4, 5, 6],
                p: [pt(), pt(), pt()],
            };
            if cross_is_zero(t.p[0], t.p[1], t.p[2]) || cross_is_zero(u.p[0], u.p[1], u.p[2]) {
                continue;
            }
            for (a, b) in [(&t, &u), (&u, &t)] {
                if let Some(m) = straddle_meets(a, b) {
                    decided += 1;
                    met += m as usize;
                    assert_eq!(m, general(a, b), "{:?} {:?}", a.p, b.p);
                }
            }
        }
        assert!(
            decided > 10000 && met > 1000 && met < decided,
            "{decided} {met}"
        );
    }

    #[test]
    fn disjoint_meet_agrees_with_lp() {
        let mut seed = 777u64;
        let mut rnd = |k: u64| {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            ((seed >> 33) % k) as f64
        };
        let (mut n_pairs, mut met, mut flat) = (0, 0, 0);
        for n in 0..200000 {
            // tiny grids: corners on the other plane, sides on lines, one plane (z = 0 half
            // the time on the smallest grid)
            let k = [3, 4, 9][n % 3];
            let planar = n % 6 == 0;
            let mut pt = || [rnd(k), rnd(k), if planar { 0.0 } else { rnd(k) }];
            let mut t = Tri {
                k: 1,
                v: [1, 2, 3],
                p: [pt(), pt(), pt()],
            };
            let u = Tri {
                k: 2,
                v: [4, 5, 6],
                p: [pt(), pt(), pt()],
            };
            if n % 6 == 3 {
                // corners of `t` in the closed `u`: weights over 8 (exact), so `t` lies in
                // `u`, often wholly inside it
                let w = |x: f64| x / 8.0;
                t.p = [0, 1, 2].map(|_| {
                    let a = rnd(9);
                    let b = rnd(9 - a as u64);
                    let c = 8.0 - a - b;
                    [0, 1, 2].map(|j| w(a * u.p[0][j] + b * u.p[1][j] + c * u.p[2][j]))
                });
            }
            if cross_is_zero(t.p[0], t.p[1], t.p[2]) || cross_is_zero(u.p[0], u.p[1], u.p[2]) {
                continue;
            }
            let m = disjoint_meet(&t, &u);
            assert_eq!(m, general(&t, &u), "{:?} {:?}", t.p, u.p);
            assert_eq!(m, disjoint_meet(&u, &t));
            n_pairs += 1;
            met += m as usize;
            flat += planar as usize;
        }
        assert!(
            n_pairs > 100000 && met > 10000 && met < n_pairs && flat > 10000,
            "{n_pairs} {met} {flat}"
        );
    }
}
