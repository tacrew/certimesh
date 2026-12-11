//! C ABI over meshcheck-core. See `include/meshcheck.h`.

use meshcheck_core::{Index, Mesh, Report, check, parse_obj, parse_ply, parse_stl};
use std::ffi::{CStr, CString, c_char, c_int};

pub struct McReport {
    report: Option<Report>,
    error: Option<CString>,
    json: CString,
}

fn cstring(s: String) -> CString {
    CString::new(s.replace('\0', "\u{fffd}")).unwrap()
}

fn finish(file: &str, result: Result<Mesh, String>) -> *mut McReport {
    let r = match result {
        Ok(m) => {
            let report = check(&m);
            let json = cstring(report.to_json(file).to_string());
            McReport {
                report: Some(report),
                error: None,
                json,
            }
        }
        Err(e) => McReport {
            report: None,
            json: cstring(serde_json::json!({"file": file, "error": e}).to_string()),
            error: Some(cstring(e)),
        },
    };
    Box::into_raw(Box::new(r))
}

/// # Safety
/// `path` must be a NUL-terminated string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn mc_check_obj_file(path: *const c_char) -> *mut McReport {
    if path.is_null() {
        return finish("", Err("null path".into()));
    }
    let path = unsafe { CStr::from_ptr(path) }
        .to_string_lossy()
        .into_owned();
    let text = std::fs::read(&path)
        .map_err(|e| e.to_string())
        .and_then(|b| String::from_utf8(b).map_err(|e| e.to_string()));
    finish(&path, text.and_then(|t| parse_obj(&t)))
}

/// # Safety
/// `path` must be a NUL-terminated string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn mc_check_stl_file(path: *const c_char) -> *mut McReport {
    if path.is_null() {
        return finish("", Err("null path".into()));
    }
    let path = unsafe { CStr::from_ptr(path) }
        .to_string_lossy()
        .into_owned();
    let bytes = std::fs::read(&path).map_err(|e| e.to_string());
    finish(&path, bytes.and_then(|b| parse_stl(&b)))
}

/// # Safety
/// `path` must be a NUL-terminated string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn mc_check_ply_file(path: *const c_char) -> *mut McReport {
    if path.is_null() {
        return finish("", Err("null path".into()));
    }
    let path = unsafe { CStr::from_ptr(path) }
        .to_string_lossy()
        .into_owned();
    let bytes = std::fs::read(&path).map_err(|e| e.to_string());
    finish(&path, bytes.and_then(|b| parse_ply(&b)))
}

/// # Safety
/// `text` must point to `len` readable bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn mc_check_obj_text(text: *const c_char, len: usize) -> *mut McReport {
    if text.is_null() && len > 0 {
        return finish("", Err("null text".into()));
    }
    let bytes = if len == 0 {
        &[][..]
    } else {
        unsafe { std::slice::from_raw_parts(text as *const u8, len) }
    };
    let result = std::str::from_utf8(bytes)
        .map_err(|e| e.to_string())
        .and_then(parse_obj);
    finish("", result)
}

/// Build a mesh from arrays; `faces` use `index_base` (0 or 1).
pub fn mesh_from_arrays(xyz: &[f64], faces: &[u64], index_base: c_int) -> Result<Mesh, String> {
    if index_base != 0 && index_base != 1 {
        return Err("index_base must be 0 or 1".into());
    }
    if let Some(i) = xyz.iter().position(|x| !x.is_finite()) {
        return Err(format!("vertex {}: coordinate is not finite", i / 3 + 1));
    }
    let vertices = xyz
        .as_chunks::<3>()
        .0
        .iter()
        .map(|c| c.map(|x| x + 0.0))
        .collect();
    let shift = (1 - index_base) as u128;
    let faces = faces
        .as_chunks::<3>()
        .0
        .iter()
        .map(|c| Index::face_n(c.map(|i| i as u128 + shift)))
        .collect();
    Ok(Mesh { vertices, faces })
}

/// # Safety
/// `xyz` must point to `3 * nverts` doubles and `faces` to `3 * nfaces` integers.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn mc_check_mesh(
    xyz: *const f64,
    nverts: usize,
    faces: *const u64,
    nfaces: usize,
    index_base: c_int,
) -> *mut McReport {
    if (xyz.is_null() && nverts > 0) || (faces.is_null() && nfaces > 0) {
        return finish("", Err("null array".into()));
    }
    let xyz = if nverts == 0 {
        &[][..]
    } else {
        unsafe { std::slice::from_raw_parts(xyz, 3 * nverts) }
    };
    let faces = if nfaces == 0 {
        &[][..]
    } else {
        unsafe { std::slice::from_raw_parts(faces, 3 * nfaces) }
    };
    finish("", mesh_from_arrays(xyz, faces, index_base))
}

/// # Safety
/// `r` must come from an `mc_check_*` function and not be freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn mc_report_ok(r: *const McReport) -> c_int {
    match unsafe { r.as_ref() }.and_then(|r| r.report.as_ref()) {
        Some(rep) => rep.ok() as c_int,
        None => -1,
    }
}

/// # Safety
/// As `mc_report_ok`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn mc_report_check(r: *const McReport, check: c_int) -> c_int {
    let Some(rep) = (unsafe { r.as_ref() }).and_then(|r| r.report.as_ref()) else {
        return -1;
    };
    match check {
        1 => rep.check1() as c_int,
        2 => rep.check2() as c_int,
        3 => rep.check3() as c_int,
        4 => rep.check4() as c_int,
        5 => rep.check5() as c_int,
        6 => rep.check6() as c_int,
        7 => rep.check7() as c_int,
        8 => rep.check8() as c_int,
        _ => -1,
    }
}

/// # Safety
/// As `mc_report_ok`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn mc_report_error(r: *const McReport) -> *const c_char {
    match unsafe { r.as_ref() }.and_then(|r| r.error.as_ref()) {
        Some(e) => e.as_ptr(),
        None => std::ptr::null(),
    }
}

/// # Safety
/// As `mc_report_ok`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn mc_report_json(r: *const McReport) -> *const c_char {
    match unsafe { r.as_ref() } {
        Some(r) => r.json.as_ptr(),
        None => std::ptr::null(),
    }
}

/// # Safety
/// `r` must come from an `mc_check_*` function; it is invalid afterwards.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn mc_report_free(r: *mut McReport) {
    if !r.is_null() {
        drop(unsafe { Box::from_raw(r) });
    }
}
