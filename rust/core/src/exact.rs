//! Exact test of whether a cross product is the zero vector.

use num_bigint::BigInt;
use num_traits::Zero;

/// `m · 2^e` with `m` an integer, exactly equal to the finite double `x`.
fn decompose(x: f64) -> (i64, i32) {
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
    x == 0.0 || (x.abs() >= f64::powi(2.0, -400) && x.abs() <= f64::powi(2.0, 400))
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

#[cfg(test)]
mod tests {
    use super::*;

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
}
