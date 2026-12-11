//! Python module `meshcheck`.
//!
//! ```python
//! import meshcheck
//! r = meshcheck.check(vertices, faces, base=0)   # sequences of (x, y, z) and (a, b, c)
//! r = meshcheck.check_obj("model.obj")
//! r = meshcheck.check_stl("model.stl")
//! r = meshcheck.check_ply("model.ply")
//! r["ok"], r["checks"]["degenerate"]["faces"]
//! ```
//! The result is the dict of `meshcheck --json`. With `base=0`, vertex and face numbers in the
//! result are 0-based too; otherwise they are 1-based as in OBJ.

use meshcheck_core::{
    Index, Mesh, check as check_mesh, check_capped, parse_obj, parse_ply, parse_stl, summarize,
    summarize_with,
};
use pyo3::buffer::PyBuffer;
use pyo3::exceptions::PyValueError;
use pyo3::prelude::*;
use pyo3::types::PyAny;
use serde_json::Value;

/// Subtract `by` from every vertex/face number in a report JSON.
fn rebase(v: &mut Value, by: u64) {
    if by == 0 {
        return;
    }
    let shift = |a: &mut Value| {
        if let Some(arr) = a.as_array_mut() {
            for x in arr {
                if let Some(n) = x.as_u64() {
                    *x = Value::from(n - by);
                }
            }
        }
    };
    let c = &mut v["checks"];
    shift(&mut c["indices"]["out_of_range_faces"]);
    shift(&mut c["indices"]["repeated_index_faces"]);
    shift(&mut c["degenerate"]["faces"]);
    for key in [
        ("edges", "boundary"),
        ("edges", "non_manifold"),
        ("orientation", "edges"),
    ] {
        if let Some(list) = c[key.0][key.1].as_array_mut() {
            for e in list {
                shift(&mut e["edge"]);
                shift(&mut e["faces"]);
            }
        }
    }
    if let Some(list) = c["self_intersection"]["pairs"].as_array_mut() {
        for d in list {
            shift(d);
        }
    }
    shift(&mut c["pinched_vertices"]["vertices"]);
    shift(&mut v["warnings"]["isolated_vertices"]);
}

fn to_py(py: Python<'_>, v: &Value) -> PyResult<Py<PyAny>> {
    let json = py.import("json")?;
    Ok(json.call_method1("loads", (v.to_string(),))?.unbind())
}

/// Points from an n×3 (or flat 3n) buffer of doubles or floats, such as a numpy array (read
/// straight from its memory), or else from a sequence of (x, y, z).
fn points(py: Python<'_>, obj: &Bound<'_, PyAny>, what: &str) -> PyResult<Vec<[f64; 3]>> {
    fn rows<T: Copy>(v: Vec<T>, what: &str, f: impl Fn(T) -> f64) -> PyResult<Vec<[f64; 3]>> {
        let (rows, rest) = v.as_chunks::<3>();
        if !rest.is_empty() {
            return Err(PyValueError::new_err(format!(
                "{what} must have 3 numbers per row"
            )));
        }
        Ok(rows.iter().map(|r| r.map(&f)).collect())
    }
    if let Ok(b) = PyBuffer::<f64>::get(obj) {
        return rows(b.to_vec(py)?, what, |x| x);
    }
    if let Ok(b) = PyBuffer::<f32>::get(obj) {
        return rows(b.to_vec(py)?, what, f64::from);
    }
    obj.extract()
}

/// Triples of integers from an n×3 (or flat 3n) buffer of 64- or 32-bit integers, such as a
/// numpy array (read straight from its memory), or else from a sequence of (a, b, c).
fn triples(py: Python<'_>, obj: &Bound<'_, PyAny>) -> PyResult<Vec<[i64; 3]>> {
    fn rows<T: Copy>(v: Vec<T>, f: impl Fn(T) -> i64) -> PyResult<Vec<[i64; 3]>> {
        let (rows, rest) = v.as_chunks::<3>();
        if !rest.is_empty() {
            return Err(PyValueError::new_err("faces must have 3 numbers per row"));
        }
        Ok(rows.iter().map(|r| r.map(&f)).collect())
    }
    if let Ok(b) = PyBuffer::<i64>::get(obj) {
        return rows(b.to_vec(py)?, |x| x);
    }
    if let Ok(b) = PyBuffer::<i32>::get(obj) {
        return rows(b.to_vec(py)?, i64::from);
    }
    if let Ok(b) = PyBuffer::<u32>::get(obj) {
        return rows(b.to_vec(py)?, i64::from);
    }
    obj.extract()
}

/// Check a mesh: `vertices` = n×3 numpy array (float64 or float32) or sequence of (x, y, z)
/// floats, `faces` = n×3 numpy array (int64, int32 or uint32) or sequence of (a, b, c) vertex
/// numbers counted from `base` (0 or 1). With `summary`, the result also has "summary":
/// the problems grouped and located (see `meshcheck-rs --summary`); its messages name vertex
/// and face numbers (1-based) only with `summary_numbers`. `summary_vertices`, if given (one
/// point per vertex), are the positions the summary speaks of (for example world coordinates);
/// the checks themselves always use `vertices`. With `max_pairs` (≥ 1), check 6 lists at most
/// that many intersecting pairs (the first, in order) and stops looking; its "truncated" says
/// whether more exist. The verdict is the same.
#[pyfunction]
#[pyo3(signature = (vertices, faces, base = 0, summary = false, summary_numbers = true, summary_vertices = None, max_pairs = None))]
#[allow(clippy::too_many_arguments)] // the Python keyword arguments
fn check(
    py: Python<'_>,
    vertices: &Bound<'_, PyAny>,
    faces: &Bound<'_, PyAny>,
    base: i64,
    summary: bool,
    summary_numbers: bool,
    summary_vertices: Option<&Bound<'_, PyAny>>,
    max_pairs: Option<usize>,
) -> PyResult<Py<PyAny>> {
    let vertices = points(py, vertices, "vertices")?;
    let faces = triples(py, faces)?;
    let summary_vertices = summary_vertices
        .map(|v| points(py, v, "summary_vertices"))
        .transpose()?;
    if max_pairs == Some(0) {
        return Err(PyValueError::new_err("max_pairs must be at least 1"));
    }
    if let Some(sv) = &summary_vertices
        && (sv.len() != vertices.len() || sv.iter().flatten().any(|x| !x.is_finite()))
    {
        return Err(PyValueError::new_err(
            "summary_vertices must have one finite point per vertex",
        ));
    }
    if base != 0 && base != 1 {
        return Err(PyValueError::new_err("base must be 0 or 1"));
    }
    if let Some(i) = vertices
        .iter()
        .position(|p| p.iter().any(|x| !x.is_finite()))
    {
        return Err(PyValueError::new_err(format!(
            "vertex {}: coordinate is not finite",
            i as i64 + base
        )));
    }
    let shift = 1 - base;
    let mesh = Mesh {
        vertices: vertices.iter().map(|p| p.map(|x| x + 0.0)).collect(),
        faces: faces
            .iter()
            .map(|f| {
                Index::face_n(f.map(|i| {
                    if i + shift < 0 {
                        0
                    } else {
                        (i + shift) as u128
                    }
                }))
            })
            .collect(),
    };
    let report = py.detach(|| match max_pairs {
        None => check_mesh(&mesh),
        Some(n) => check_capped(&mesh, n),
    });
    let mut v = report.to_json("");
    rebase(&mut v, shift as u64);
    if summary {
        v["summary"] = py.detach(|| match summary_vertices {
            None => summarize_with(&mesh, &report, summary_numbers),
            Some(sv) => {
                let placed = Mesh {
                    vertices: sv,
                    faces: mesh.faces.clone(),
                };
                summarize_with(&placed, &report, summary_numbers)
            }
        });
    }
    to_py(py, &v)
}

/// Check an OBJ file. Raises ValueError if it cannot be read. Numbers are 1-based.
#[pyfunction]
fn check_obj(py: Python<'_>, path: &str) -> PyResult<Py<PyAny>> {
    let text = std::fs::read_to_string(path).map_err(|e| PyValueError::new_err(e.to_string()))?;
    let mesh = parse_obj(&text).map_err(PyValueError::new_err)?;
    let report = py.detach(|| check_mesh(&mesh));
    let mut v = report.to_json(path);
    v["summary"] = py.detach(|| summarize(&mesh, &report));
    to_py(py, &v)
}

/// Check an STL file (binary or ASCII). Raises ValueError if it cannot be read. Numbers are
/// 1-based; vertices are the distinct corner positions, numbered by first appearance.
#[pyfunction]
fn check_stl(py: Python<'_>, path: &str) -> PyResult<Py<PyAny>> {
    let bytes = std::fs::read(path).map_err(|e| PyValueError::new_err(e.to_string()))?;
    let mesh = parse_stl(&bytes).map_err(PyValueError::new_err)?;
    let report = py.detach(|| check_mesh(&mesh));
    let mut v = report.to_json(path);
    v["summary"] = py.detach(|| summarize(&mesh, &report));
    to_py(py, &v)
}

/// Check a PLY file (ASCII or binary). Raises ValueError if it cannot be read. Numbers are
/// 1-based.
#[pyfunction]
fn check_ply(py: Python<'_>, path: &str) -> PyResult<Py<PyAny>> {
    let bytes = std::fs::read(path).map_err(|e| PyValueError::new_err(e.to_string()))?;
    let mesh = parse_ply(&bytes).map_err(PyValueError::new_err)?;
    let report = py.detach(|| check_mesh(&mesh));
    let mut v = report.to_json(path);
    v["summary"] = py.detach(|| summarize(&mesh, &report));
    to_py(py, &v)
}

#[pymodule]
#[pyo3(name = "meshcheck")]
fn meshcheck(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_function(wrap_pyfunction!(check, m)?)?;
    m.add_function(wrap_pyfunction!(check_obj, m)?)?;
    m.add_function(wrap_pyfunction!(check_stl, m)?)?;
    m.add_function(wrap_pyfunction!(check_ply, m)?)?;
    Ok(())
}
