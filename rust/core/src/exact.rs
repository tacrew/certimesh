// SPDX-License-Identifier: GPL-3.0-or-later
//! Exact geometric predicates on doubles: a floating-point filter, then big integers.

use num_bigint::{BigInt, Sign};
use num_traits::Zero;

/// `m · 2^e` with `m` an integer, exactly equal to the finite double `x`.
pub fn decompose(x: f64) -> (i64, i32) {
    if x == 0.0 {
        return (0, 0);
    }
    let bits = x.to_bits();
    let sign = if bits >> 63 == 1 { -1 } else { 1 };
    let exp = ((bits >> 52) & 0x7ff) as i32;
    let frac = (bits & ((1u64 << 52) - 1)) as i64;
    let (m, e) = if exp == 0 {
        (frac, -1074)
    } else {
        (frac | (1 << 52), exp - 1075)
    };
    (sign * m, e)
}

/// Exactly `(a - b)(c - d) - (e - f)(g - h)` == 0, for finite doubles.
fn det_is_zero_exact(v: [f64; 8]) -> bool {
    let parts = v.map(decompose);
    let emin = parts
        .iter()
        .filter(|p| p.0 != 0)
        .map(|p| p.1)
        .min()
        .unwrap_or(0);
    let n: Vec<BigInt> = parts
        .iter()
        .map(|&(m, e)| BigInt::from(m) << (e - emin).max(0) as usize)
        .collect();
    let det = (&n[0] - &n[1]) * (&n[2] - &n[3]) - (&n[4] - &n[5]) * (&n[6] - &n[7]);
    det.is_zero()
}

/// In range for the floating-point filter: 0 or 2^-400 ≤ |x| ≤ 2^400. Then no difference or
/// product below can underflow or overflow, and Shewchuk's orient2d error bound holds.
fn tame(x: f64) -> bool {
    in_range(x, 400)
}

/// `(a - b)(c - d) - (e - f)(g - h)` with `[a, b, c, d, e, f, g, h] = v` is exactly zero.
/// The callers pass a 2D cross product of two differences, the shape of Shewchuk's orient2d.
fn det_is_zero(v: [f64; 8]) -> bool {
    if v.iter().all(|&x| tame(x)) {
        let left = (v[0] - v[1]) * (v[2] - v[3]);
        let right = (v[4] - v[5]) * (v[6] - v[7]);
        let det = left - right;
        // ccwerrboundA = (3 + 16 eps) eps, eps = 2^-53
        let eps = f64::EPSILON / 2.0;
        let bound = (3.0 + 16.0 * eps) * eps * (left.abs() + right.abs());
        if det.abs() > bound {
            return false;
        }
    }
    det_is_zero_exact(v)
}

/// The cross product `(q - p) × (r - p)` is exactly the zero vector.
pub fn cross_is_zero(p: [f64; 3], q: [f64; 3], r: [f64; 3]) -> bool {
    // component (i, j) = (q_i - p_i)(r_j - p_j) - (q_j - p_j)(r_i - p_i)
    [(1, 2), (2, 0), (0, 1)]
        .iter()
        .all(|&(i, j)| det_is_zero([q[i], p[i], r[j], p[j], q[j], p[j], r[i], p[i]]))
}

/// Doubles as integers `m · 2^(e - emin)`, scaled by a common power of two.
fn scaled(v: &[f64]) -> Vec<BigInt> {
    let parts: Vec<(i64, i32)> = v.iter().map(|&x| decompose(x)).collect();
    let emin = parts
        .iter()
        .filter(|p| p.0 != 0)
        .map(|p| p.1)
        .min()
        .unwrap_or(0);
    parts
        .iter()
        .map(|&(m, e)| BigInt::from(m) << (e - emin).max(0) as usize)
        .collect()
}

fn sign(x: &BigInt) -> i32 {
    match x.sign() {
        Sign::Minus => -1,
        Sign::NoSign => 0,
        Sign::Plus => 1,
    }
}

/// Sign of `(b - a) × (c - a)` in the plane: 1 when `a, b, c` turn left.
pub fn orient2d(a: [f64; 2], b: [f64; 2], c: [f64; 2]) -> i32 {
    orient2d_filter(a, b, c).unwrap_or_else(|| {
        if [a, b, c].iter().flatten().all(|&x| tame(x)) {
            // Shewchuk's adaptive exact arithmetic on doubles: exact while nothing underflows
            // or overflows, which the range above ensures (products of two differences)
            let p = |x: [f64; 2]| robust::Coord { x: x[0], y: x[1] };
            return sgn(robust::orient2d(p(a), p(b), p(c)));
        }
        let v = [b[0], a[0], c[1], a[1], b[1], a[1], c[0], a[0]];
        let n = scaled(&v);
        sign(&((&n[0] - &n[1]) * (&n[2] - &n[3]) - (&n[4] - &n[5]) * (&n[6] - &n[7])))
    })
}

/// `orient2d` when the floating-point filter alone can tell, else `None`.
pub fn orient2d_filter(a: [f64; 2], b: [f64; 2], c: [f64; 2]) -> Option<i32> {
    let v = [b[0], a[0], c[1], a[1], b[1], a[1], c[0], a[0]];
    if v.iter().all(|&x| tame(x)) {
        let left = (v[0] - v[1]) * (v[2] - v[3]);
        let right = (v[4] - v[5]) * (v[6] - v[7]);
        let det = left - right;
        let eps = f64::EPSILON / 2.0;
        let bound = (3.0 + 16.0 * eps) * eps * (left.abs() + right.abs());
        if det > bound {
            return Some(1);
        }
        if -det > bound {
            return Some(-1);
        }
    }
    None
}

/// In range for the orient3d filter: 0 or 2^-250 ≤ |x| ≤ 2^250 (products of three differences
/// neither underflow nor overflow).
fn tame3(x: f64) -> bool {
    in_range(x, 250)
}

/// `x` is 0 or `2^-e ≤ |x| ≤ 2^e`, by its bits (nonnegative doubles order as their bits;
/// NaN and infinities are out).
#[inline(always)]
fn in_range(x: f64, e: u64) -> bool {
    let b = x.to_bits() & !(1u64 << 63);
    b == 0 || ((1023 - e) << 52 <= b && b <= (1023 + e) << 52)
}

/// Sign of `det[b - a, c - a, d - a]`: 1 when `d` is on the side of the plane `a b c` that
/// `(b - a) × (c - a)` points to.
pub fn orient3d(a: [f64; 3], b: [f64; 3], c: [f64; 3], d: [f64; 3]) -> i32 {
    orient3d_filter(a, b, c, d).unwrap_or_else(|| {
        if [a, b, c, d].iter().flatten().all(|&x| tame3(x)) {
            // Shewchuk's adaptive exact arithmetic on doubles, exact in this range (products of
            // three differences neither underflow nor overflow); his orient3d is
            // det[a - d, b - d, c - d] = -det[b - a, c - a, d - a]. Coplanar faces (flat parts
            // of a model) make the filter fail on every pair: big integers were 20 times slower.
            let p = |x: [f64; 3]| robust::Coord3D {
                x: x[0],
                y: x[1],
                z: x[2],
            };
            return -sgn(robust::orient3d(p(a), p(b), p(c), p(d)));
        }
        orient3d_exact([a, b, c, d])
    })
}

fn sgn(x: f64) -> i32 {
    if x > 0.0 {
        1
    } else if x < 0.0 {
        -1
    } else {
        0
    }
}

/// `orient3d` when the floating-point filter alone can tell, else `None`.
pub fn orient3d_filter(a: [f64; 3], b: [f64; 3], c: [f64; 3], d: [f64; 3]) -> Option<i32> {
    let all = [a, b, c, d];
    if all.iter().flatten().all(|&x| tame3(x)) {
        let (bx, by, bz) = (b[0] - a[0], b[1] - a[1], b[2] - a[2]);
        let (cx, cy, cz) = (c[0] - a[0], c[1] - a[1], c[2] - a[2]);
        let (dx, dy, dz) = (d[0] - a[0], d[1] - a[1], d[2] - a[2]);
        let (m1, m2) = (cy * dz, cz * dy);
        let (m3, m4) = (cz * dx, cx * dz);
        let (m5, m6) = (cx * dy, cy * dx);
        let det = bx * (m1 - m2) + by * (m3 - m4) + bz * (m5 - m6);
        let perm = (m1.abs() + m2.abs()) * bx.abs()
            + (m3.abs() + m4.abs()) * by.abs()
            + (m5.abs() + m6.abs()) * bz.abs();
        // o3derrboundA = (7 + 56 eps) eps
        let eps = f64::EPSILON / 2.0;
        let bound = (7.0 + 56.0 * eps) * eps * perm;
        if det > bound {
            return Some(1);
        }
        if -det > bound {
            return Some(-1);
        }
    }
    None
}

/// Sign of `det[u₁ - u₀, v₁ - v₀, w₁ - w₀]` (three vectors, each the difference of two points).
/// Each difference is rounded once, as in orient3d, so Shewchuk's orient3d bound holds.
pub fn det3diff(u: [[f64; 3]; 2], v: [[f64; 3]; 2], w: [[f64; 3]; 2]) -> i32 {
    det3diff_filter(u, v, w).unwrap_or_else(|| {
        let n = scaled(&[u[0], u[1], v[0], v[1], w[0], w[1]].concat());
        let d = |i: usize, j: usize| &n[6 * i + 3 + j] - &n[6 * i + j];
        let (bx, by, bz) = (d(0, 0), d(0, 1), d(0, 2));
        let (cx, cy, cz) = (d(1, 0), d(1, 1), d(1, 2));
        let (dx, dy, dz) = (d(2, 0), d(2, 1), d(2, 2));
        sign(
            &(bx * (&cy * &dz - &cz * &dy)
                + by * (&cz * &dx - &cx * &dz)
                + bz * (cx * dy - cy * dx)),
        )
    })
}

/// `det3diff` when the floating-point filter alone can tell, else `None`.
pub fn det3diff_filter(u: [[f64; 3]; 2], v: [[f64; 3]; 2], w: [[f64; 3]; 2]) -> Option<i32> {
    if [u, v, w].iter().flatten().flatten().all(|&x| tame3(x)) {
        let (bx, by, bz) = (u[1][0] - u[0][0], u[1][1] - u[0][1], u[1][2] - u[0][2]);
        let (cx, cy, cz) = (v[1][0] - v[0][0], v[1][1] - v[0][1], v[1][2] - v[0][2]);
        let (dx, dy, dz) = (w[1][0] - w[0][0], w[1][1] - w[0][1], w[1][2] - w[0][2]);
        let (m1, m2) = (cy * dz, cz * dy);
        let (m3, m4) = (cz * dx, cx * dz);
        let (m5, m6) = (cx * dy, cy * dx);
        let det = bx * (m1 - m2) + by * (m3 - m4) + bz * (m5 - m6);
        let perm = (m1.abs() + m2.abs()) * bx.abs()
            + (m3.abs() + m4.abs()) * by.abs()
            + (m5.abs() + m6.abs()) * bz.abs();
        let eps = f64::EPSILON / 2.0;
        let bound = (7.0 + 56.0 * eps) * eps * perm;
        if det > bound {
            return Some(1);
        }
        if -det > bound {
            return Some(-1);
        }
    }
    None
}

fn orient3d_exact(all: [[f64; 3]; 4]) -> i32 {
    let n = scaled(&all.concat());
    let d3 = |i: usize, j: usize| &n[3 * i + j] - &n[j];
    let (bx, by, bz) = (d3(1, 0), d3(1, 1), d3(1, 2));
    let (cx, cy, cz) = (d3(2, 0), d3(2, 1), d3(2, 2));
    let (dx, dy, dz) = (d3(3, 0), d3(3, 1), d3(3, 2));
    sign(&(bx * (&cy * &dz - &cz * &dy) + by * (&cz * &dx - &cx * &dz) + bz * (cx * dy - cy * dx)))
}

/// The sign of `Σ p · (q × r)` over the triangles: six times the enclosed volume (check 8).
/// Floating-point first with a bound on its error; exact when the sum is too close to 0.
/// `tris` gives the triangles afresh each time it is called (it is read twice, never stored).
pub fn volume_sign<I: Iterator<Item = [[f64; 3]; 3]>>(tris: impl Fn() -> I) -> i32 {
    let terms = |t: &[[f64; 3]; 3]| {
        let [p, q, r] = *t;
        [
            (p[0], q[1], r[2], 1i32),
            (p[0], q[2], r[1], -1),
            (p[1], q[2], r[0], 1),
            (p[1], q[0], r[2], -1),
            (p[2], q[0], r[1], 1),
            (p[2], q[1], r[0], -1),
        ]
    };
    // filter: with every coordinate 0 or in [2^-250, 2^250] no product under- or overflows; each
    // product is off by at most 2u + u² relative and the sum of N terms by (N-1)u of Σ|terms|
    if tris().all(|t| t.iter().flatten().all(|&c| tame3(c))) {
        let (mut s, mut a, mut n) = (0.0f64, 0.0f64, 0usize);
        for t in tris() {
            for (x, y, z, sg) in terms(&t) {
                let v = x * y * z;
                s += if sg > 0 { v } else { -v };
                a += v.abs();
                n += 1;
            }
        }
        let bound = 2.0 * (n as f64 + 4.0) * f64::EPSILON * a;
        if s.abs() > bound {
            return if s > 0.0 { 1 } else { -1 };
        }
    }
    // exact: every product is an integer times a power of 2; with the smallest power known
    // (a first pass), the sum is one big integer, built without keeping the terms
    let product = |x: f64, y: f64, z: f64| {
        let (dx, dy, dz) = (decompose(x), decompose(y), decompose(z));
        let m = BigInt::from(dx.0) * BigInt::from(dy.0) * BigInt::from(dz.0);
        (m, dx.1 + dy.1 + dz.1)
    };
    let nonzero = |x: f64, y: f64, z: f64| x != 0.0 && y != 0.0 && z != 0.0;
    let Some(emin) = tris()
        .flat_map(|t| terms(&t))
        .filter(|&(x, y, z, _)| nonzero(x, y, z))
        .map(|(x, y, z, _)| product(x, y, z).1)
        .min()
    else {
        return 0;
    };
    let mut total = BigInt::zero();
    for t in tris() {
        for (x, y, z, sg) in terms(&t) {
            if nonzero(x, y, z) {
                let (m, e) = product(x, y, z);
                total += (m * sg) << ((e - emin) as usize);
            }
        }
    }
    sign(&total)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn range_by_bits() {
        let p = |k: i32| f64::powi(2.0, k);
        for (x, e, want) in [
            (0.0, 250, true),
            (-0.0, 250, true),
            (p(250), 250, true),
            (-p(-250), 250, true),
            (p(250) * (1.0 + f64::EPSILON), 250, false),
            (p(-251), 250, false),
            (p(-250) * (1.0 - f64::EPSILON / 2.0), 250, false),
            (f64::NAN, 250, false),
            (f64::INFINITY, 400, false),
            (p(400), 400, true),
            (p(-401), 400, false),
            (1.5, 400, true),
        ] {
            assert_eq!(in_range(x, e), want, "{x:e} {e}");
            if !x.is_nan() {
                assert_eq!(
                    in_range(x, e),
                    x == 0.0 || (x.abs() >= p(-(e as i32)) && x.abs() <= p(e as i32))
                );
            }
        }
    }

    #[test]
    fn decompose_known_values() {
        assert_eq!(decompose(1.0), (1 << 52, -52));
        assert_eq!(decompose(-3.0), (-(3 << 51), -51));
        assert_eq!(decompose(5e-324), (1, -1074));
        assert_eq!(decompose(f64::MAX), ((1 << 53) - 1, 971));
        assert_eq!(decompose(0.1), (0x1999999999999a, -56));
    }

    #[test]
    fn near_degenerate_cases() {
        // float cross product is 0, exact is -2^-104
        let p = [0.0, 0.0, 0.0];
        let q = [1.0000000000000004, 1.0000000000000002, 0.0];
        let r = [1.0000000000000002, 1.0, 0.0];
        assert!(!cross_is_zero(p, q, r));
        // exactly collinear, float cross product is not 0
        let p = [4.0, 5.0, 0.0];
        let q = [-1.9984014443252818e-15, -2.4980018054066022e-15, 0.0];
        let r = [0.0, 0.0, 0.0];
        assert!(cross_is_zero(p, q, r));
        // tiny coordinates: products underflow in floating point
        let p = [0.0, 0.0, 0.0];
        let q = [1e-300, 2e-300, 0.0];
        let r = [2e-300, 3e-300, 0.0];
        assert!(!cross_is_zero(p, q, r));
    }

    /// The adaptive double arithmetic gives the big integers' signs, also on exactly coplanar
    /// and collinear points, one unit in the last place off them, and at the ends of the range.
    #[test]
    fn adaptive_agrees_with_big_integers() {
        let mut st = 0x9e3779b97f4a7c15u64;
        let mut next = move || {
            st = st.wrapping_add(0x9e3779b97f4a7c15);
            let mut z = st;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
            z ^ (z >> 31)
        };
        let ulp = |x: f64, up: bool| {
            if x == 0.0 {
                return x;
            }
            let b = x.to_bits();
            f64::from_bits(if (x > 0.0) == up { b + 1 } else { b - 1 })
        };
        let scales = [-245, -200, -60, -1, 0, 3, 60, 200, 245];
        let (mut zeros3, mut zeros2) = (0, 0);
        for _ in 0..300_000 {
            let e = scales[(next() % scales.len() as u64) as usize];
            let sc = f64::powi(2.0, e);
            let small = next() % 2 == 0;
            let mut coord = || {
                let r = next();
                if small {
                    ((r % 33) as f64 - 16.0) * sc
                } else {
                    (((r >> 11) as f64) / (1u64 << 53) as f64 * 2.0 - 1.0) * sc
                }
            };
            let mut pt = || [coord(), coord(), coord()];
            let (a, b, c) = (pt(), pt(), pt());
            let mut d = pt();
            match next() % 3 {
                // on the plane: a + s (b - a) + t (c - a), exact for small coordinates
                0 => {
                    let (s, t) = ((next() % 5) as f64 - 2.0, (next() % 5) as f64 - 2.0);
                    d = [0, 1, 2].map(|i| a[i] + s * (b[i] - a[i]) + t * (c[i] - a[i]));
                }
                // and one unit in the last place off it
                1 => {
                    let (s, t) = ((next() % 5) as f64 - 2.0, (next() % 5) as f64 - 2.0);
                    d = [0, 1, 2].map(|i| a[i] + s * (b[i] - a[i]) + t * (c[i] - a[i]));
                    let k = (next() % 3) as usize;
                    d[k] = ulp(d[k], next() % 2 == 0);
                }
                _ => {}
            }
            if ![a, b, c, d].iter().flatten().all(|&x| tame3(x)) {
                continue;
            }
            let want = orient3d_exact([a, b, c, d]);
            assert_eq!(orient3d(a, b, c, d), want, "{a:?} {b:?} {c:?} {d:?}");
            zeros3 += (want == 0) as u32;
            let (a2, b2, c2) = ([a[0], a[1]], [b[0], b[1]], [d[0], d[1]]);
            let n = scaled(&[b2[0], a2[0], c2[1], a2[1], b2[1], a2[1], c2[0], a2[0]]);
            let want =
                sign(&((&n[0] - &n[1]) * (&n[2] - &n[3]) - (&n[4] - &n[5]) * (&n[6] - &n[7])));
            assert_eq!(orient2d(a2, b2, c2), want, "{a2:?} {b2:?} {c2:?}");
            zeros2 += (want == 0) as u32;
        }
        assert!(zeros3 > 30_000 && zeros2 > 1_000, "{zeros3} {zeros2}");
    }

    #[test]
    fn orient_signs() {
        assert_eq!(orient2d([0.0, 0.0], [1.0, 0.0], [0.0, 1.0]), 1);
        assert_eq!(orient2d([0.0, 0.0], [0.0, 1.0], [1.0, 0.0]), -1);
        assert_eq!(orient2d([0.0, 0.0], [1.0, 1.0], [3.0, 3.0]), 0);
        // the float determinant is 0 here; exactly it is not
        assert_eq!(
            orient2d(
                [0.0, 0.0],
                [1.0000000000000004, 1.0000000000000002],
                [1.0000000000000002, 1.0]
            ),
            -1
        );
        let o = [0.0, 0.0, 0.0];
        let (x, y) = ([1.0, 0.0, 0.0], [0.0, 1.0, 0.0]);
        assert_eq!(orient3d(o, x, y, [0.3, 0.3, 1.0]), 1);
        assert_eq!(orient3d(o, x, y, [0.3, 0.3, -1e-300]), -1);
        assert_eq!(orient3d(o, x, y, [5.0, 7.0, 0.0]), 0);
        assert_eq!(orient3d(o, x, y, [0.3, 0.3, f64::powi(2.0, -1074)]), 1);
        assert_eq!(
            orient3d(
                [0.1, 0.2, 0.3],
                [0.4, 0.5, 0.6],
                [0.7, 0.8, 0.9],
                [1.0, 1.1, 1.2]
            ),
            orient3d_slow()
        );
    }

    fn orient3d_slow() -> i32 {
        let n = scaled(&[0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 1.0, 1.1, 1.2]);
        let d = |i: usize, j: usize| &n[3 * i + j] - &n[j];
        sign(
            &(d(1, 0) * (d(2, 1) * d(3, 2) - d(2, 2) * d(3, 1))
                + d(1, 1) * (d(2, 2) * d(3, 0) - d(2, 0) * d(3, 2))
                + d(1, 2) * (d(2, 0) * d(3, 1) - d(2, 1) * d(3, 0))),
        )
    }
}
