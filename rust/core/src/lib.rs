//! Fast implementation of the meshcheck checks (1–6).
//!
//! The specification and the proved reference implementation are in `lean/`. This crate must
//! give exactly the same answers; `scripts/difftest.py` compares the two on many inputs.
//! Arithmetic is exact: a floating-point filter decides the easy cases and exact big-integer
//! arithmetic decides the rest.

pub mod check;
pub mod exact;
pub mod intersect;
pub mod parse;

pub use check::{Report, check};
pub use parse::{Index, Mesh, parse_obj};
