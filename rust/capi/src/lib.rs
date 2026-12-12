// SPDX-License-Identifier: GPL-3.0-or-later
//! C ABI over certimesh-core. See `include/certimesh.h`.

use certimesh_core::{Mesh, Report, check, parse_obj_bytes, parse_ply, parse_stl, read_file};
use std::ffi::{CStr, CString, c_char, c_int};

pub struct CertimeshReport {
    report: Option<Report>,
    error: Option<CString>,
    json: CString,
}

fn cstring(s: String) -> CString {
    CString::new(s.replace('\0', "\u{fffd}")).unwrap()
}

fn finish(file: &str, result: Result<Mesh, String>) -> *mut CertimeshReport {
    let r = match result {
        Ok(m) => {
            let report = check(&m);
            let json = cstring(report.to_json(file).to_string());
            CertimeshReport {
                report: Some(report),
                error: None,
                json,
            }
        }
        Err(e) => CertimeshReport {
            report: None,
            json: cstring(serde_json::json!({"file": file, "error": e}).to_string()),
            error: Some(cstring(e)),
        },
    };
    Box::into_raw(Box::new(r))
}

/// The report on the file at `path`, read by `parse`.
///
/// # Safety
/// `path` must be null or a NUL-terminated string.
unsafe fn check_file(
    path: *const c_char,
    parse: fn(&[u8]) -> Result<Mesh, String>,
) -> *mut CertimeshReport {
    if path.is_null() {
        return finish("", Err("null path".into()));
    }
    let path = unsafe { CStr::from_ptr(path) }
        .to_string_lossy()
        .into_owned();
    finish(&path, read_file(&path).and_then(|b| parse(&b)))
}

/// # Safety
/// `path` must be a NUL-terminated string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn certimesh_check_obj_file(path: *const c_char) -> *mut CertimeshReport {
    unsafe { check_file(path, parse_obj_bytes) }
}

/// # Safety
/// `path` must be a NUL-terminated string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn certimesh_check_stl_file(path: *const c_char) -> *mut CertimeshReport {
    unsafe { check_file(path, parse_stl) }
}

/// # Safety
/// `path` must be a NUL-terminated string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn certimesh_check_ply_file(path: *const c_char) -> *mut CertimeshReport {
    unsafe { check_file(path, parse_ply) }
}

/// # Safety
/// `text` must point to `len` readable bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn certimesh_check_obj_text(
    text: *const c_char,
    len: usize,
) -> *mut CertimeshReport {
    if text.is_null() && len > 0 {
        return finish("", Err("null text".into()));
    }
    let bytes = if len == 0 {
        &[][..]
    } else {
        unsafe { std::slice::from_raw_parts(text as *const u8, len) }
    };
    finish("", parse_obj_bytes(bytes))
}

/// # Safety
/// `xyz` must point to `3 * nverts` doubles and `faces` to `3 * nfaces` integers.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn certimesh_check_mesh(
    xyz: *const f64,
    nverts: usize,
    faces: *const u64,
    nfaces: usize,
    index_base: c_int,
) -> *mut CertimeshReport {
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
    if index_base != 0 && index_base != 1 {
        return finish("", Err("index_base must be 0 or 1".into()));
    }
    let points = xyz.as_chunks::<3>().0.iter().copied();
    let faces = faces.as_chunks::<3>().0.iter().map(|f| f.map(i128::from));
    finish("", Mesh::from_arrays(points, faces, index_base.into()))
}

/// # Safety
/// `r` must come from an `certimesh_check_*` function and not be freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn certimesh_report_ok(r: *const CertimeshReport) -> c_int {
    match unsafe { r.as_ref() }.and_then(|r| r.report.as_ref()) {
        Some(rep) => rep.ok() as c_int,
        None => -1,
    }
}

/// # Safety
/// As `certimesh_report_ok`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn certimesh_report_check(r: *const CertimeshReport, check: c_int) -> c_int {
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
/// As `certimesh_report_ok`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn certimesh_report_error(r: *const CertimeshReport) -> *const c_char {
    match unsafe { r.as_ref() }.and_then(|r| r.error.as_ref()) {
        Some(e) => e.as_ptr(),
        None => std::ptr::null(),
    }
}

/// # Safety
/// As `certimesh_report_ok`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn certimesh_report_json(r: *const CertimeshReport) -> *const c_char {
    match unsafe { r.as_ref() } {
        Some(r) => r.json.as_ptr(),
        None => std::ptr::null(),
    }
}

/// # Safety
/// `r` must come from an `certimesh_check_*` function; it is invalid afterwards.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn certimesh_report_free(r: *mut CertimeshReport) {
    if !r.is_null() {
        drop(unsafe { Box::from_raw(r) });
    }
}
