// SPDX-License-Identifier: GPL-3.0-or-later
//! Reading a mesh from a file or from arrays: shared by the command line, the C library and
//! the Python module, so that they read alike and fail with the same messages.

use crate::{Index, Mesh, Msh, parse_msh, parse_obj, parse_ply, parse_stl};

/// A parsed input file.
pub enum Loaded {
    Surface(Mesh),
    Tet(Msh),
}

/// The bytes of a file, or the system's message.
pub fn read_file(path: &str) -> Result<Vec<u8>, String> {
    std::fs::read(path).map_err(|e| e.to_string())
}

/// An OBJ file's bytes, which must be UTF-8.
pub fn parse_obj_bytes(bytes: &[u8]) -> Result<Mesh, String> {
    parse_obj(std::str::from_utf8(bytes).map_err(|e| e.to_string())?)
}

/// A mesh read from `bytes`, the format chosen by the extension of `name` (case ignored):
/// `.stl`, `.ply`, `.msh`, anything else OBJ.
pub fn load_bytes(name: &str, bytes: &[u8]) -> Result<Loaded, String> {
    let ext = name.to_lowercase();
    if ext.ends_with(".stl") {
        parse_stl(bytes).map(Loaded::Surface)
    } else if ext.ends_with(".ply") {
        parse_ply(bytes).map(Loaded::Surface)
    } else if ext.ends_with(".msh") {
        parse_msh(std::str::from_utf8(bytes).map_err(|e| e.to_string())?).map(Loaded::Tet)
    } else {
        parse_obj_bytes(bytes).map(Loaded::Surface)
    }
}

/// `load_bytes` on the file at `path`.
pub fn load_file(path: &str) -> Result<Loaded, String> {
    load_bytes(path, &read_file(path)?)
}

impl Mesh {
    /// A mesh from its points and faces, the faces' vertex numbers counted from `base` (0 or
    /// 1). A number below `base` becomes 0, which check 1 reports as out of range. Points
    /// must be finite (the error names the first that is not, counted from `base`); -0 is
    /// taken as 0.
    pub fn from_arrays(
        points: impl IntoIterator<Item = [f64; 3]>,
        faces: impl IntoIterator<Item = [i128; 3]>,
        base: i64,
    ) -> Result<Mesh, String> {
        let mut vertices = Vec::new();
        for (i, p) in points.into_iter().enumerate() {
            if p.iter().any(|x| !x.is_finite()) {
                return Err(format!(
                    "vertex {}: coordinate is not finite",
                    i as i64 + base
                ));
            }
            vertices.push(p.map(|x| x + 0.0));
        }
        let shift = 1 - base as i128;
        let faces = faces
            .into_iter()
            .map(|f| Index::face_n(f.map(|i| (i + shift).max(0) as u128)))
            .collect();
        Ok(Mesh { vertices, faces })
    }
}
