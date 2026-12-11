// SPDX-License-Identifier: GPL-3.0-or-later
//! Fast implementation of the certimesh checks (1–8).
//!
//! The specification and the proved reference implementation are in `lean/`. This crate must
//! give exactly the same answers; `scripts/difftest.py` compares the two on many inputs.
//! Arithmetic is exact: a floating-point filter decides the easy cases, Shewchuk's adaptive
//! exact arithmetic on doubles (the `robust` crate) most of the rest, and big integers what is
//! left (coordinates of extreme size, and the linear program).

pub mod check;
pub mod exact;
pub mod intersect;
pub mod load;
pub mod msh;
pub mod parse;
pub mod ply;
pub mod stl;
pub mod summary;
pub mod tet;

pub use check::{Report, check, check_capped};
pub use load::{Loaded, load_bytes, load_file, parse_obj_bytes, read_file};
pub use msh::{Msh, parse_msh};
pub use parse::{Index, Mesh, Number, parse_obj};
pub use ply::parse_ply;
pub use stl::parse_stl;
pub use summary::{summarize, summarize_with, summary_text};
pub use tet::{TetReport, tet_check};
