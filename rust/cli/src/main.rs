// SPDX-License-Identifier: GPL-3.0-or-later
//! `certimesh-rs [--json] [--summary] [--max-pairs N] model.obj|.stl|.ply|.msh`.
//!
//! Without `--summary`, the same output and exit codes as the Lean program, byte for byte
//! (`scripts/difftest.py`). `--summary` (not in the Lean program) groups the report into
//! problems with places, as the Blender extension's feedback does.

use certimesh_core::check::EdgeFaces;
use certimesh_core::tet::{Key, Names};
use certimesh_core::{
    Loaded, Msh, Report, TetReport, check, check_capped, load_file, summarize, summary_text,
    tet_check,
};
use std::process::ExitCode;

const LIMIT: usize = 20;

fn show_list<T>(xs: &[T], f: impl Fn(&T) -> String) -> String {
    let shown: Vec<String> = xs.iter().take(LIMIT).map(f).collect();
    let shown = shown.join(", ");
    if xs.len() > LIMIT {
        format!("{shown}, … ({} in all)", xs.len())
    } else {
        shown
    }
}

fn faces(ks: &[usize]) -> String {
    format!(
        "[{}]",
        ks.iter()
            .map(|k| k.to_string())
            .collect::<Vec<_>>()
            .join(", ")
    )
}

fn show_edge(x: &EdgeFaces) -> String {
    format!("{}-{} (faces {})", x.edge.0, x.edge.1, faces(&x.faces))
}

/// JSON as the Lean program writes it: scalars and arrays of scalars on one line, objects and
/// other arrays one item per line, two spaces per level.
fn pretty(v: &serde_json::Value, indent: &str) -> String {
    use serde_json::Value;
    match v {
        Value::Array(xs) if xs.is_empty() => "[]".into(),
        Value::Array(xs) if xs.iter().all(|x| !x.is_array() && !x.is_object()) => {
            let items: Vec<String> = xs.iter().map(|x| pretty(x, indent)).collect();
            format!("[{}]", items.join(", "))
        }
        Value::Array(xs) => {
            let i = format!("{indent}  ");
            let items: Vec<String> = xs.iter().map(|x| format!("{i}{}", pretty(x, &i))).collect();
            format!("[\n{}\n{indent}]", items.join(",\n"))
        }
        Value::Object(kvs) if kvs.is_empty() => "{}".into(),
        Value::Object(kvs) => {
            let i = format!("{indent}  ");
            let items: Vec<String> = kvs
                .iter()
                .map(|(k, x)| format!("{i}{}: {}", Value::String(k.clone()), pretty(x, &i)))
                .collect();
            format!("{{\n{}\n{indent}}}", items.join(",\n"))
        }
        scalar => scalar.to_string(),
    }
}

fn verdict(b: bool) -> &'static str {
    if b { "OK" } else { "NG" }
}

/// `[OK] title` or `[NG] title`.
fn head(out: &mut String, ok: bool, title: &str) {
    *out += &format!("[{}] {title}\n", verdict(ok));
}

/// `warning: label` and the list, when the list is not empty.
fn warning<T>(out: &mut String, label: &str, xs: &[T], f: impl Fn(&T) -> String) {
    if !xs.is_empty() {
        *out += &format!("warning: {label}{}\n", show_list(xs, f));
    }
}

/// An indented `label` and the list, when the list is not empty.
fn detail<T>(out: &mut String, label: &str, xs: &[T], f: impl Fn(&T) -> String) {
    if !xs.is_empty() {
        *out += &format!("       {label}{}\n", show_list(xs, f));
    }
}

fn volume_note(sign: i32, closed: bool) -> String {
    let what = if sign < 0 {
        "inside out: the enclosed volume is negative (faces wound clockwise seen from outside)"
    } else {
        "encloses no volume (empty, flat or double-sided)"
    };
    let tail = if closed {
        ""
    } else {
        "; the surface is not closed, so this is only indicative"
    };
    format!("       {what}{tail}\n")
}

fn report_text(path: &str, r: &Report) -> String {
    let mut out = format!("{path}: {} vertices, {} faces\n", r.vertices, r.faces);
    let num = |k: &usize| k.to_string();
    head(&mut out, r.check1(), "1. vertex numbers");
    detail(&mut out, "out of range: faces ", &r.out_of_range, num);
    detail(&mut out, "repeated vertex: faces ", &r.repeated_index, num);
    head(&mut out, r.check2(), "2. no degenerate faces");
    detail(&mut out, "degenerate: faces ", &r.degenerate, num);
    head(&mut out, r.check3(), "3. every edge on exactly 2 faces");
    detail(
        &mut out,
        "boundary edges (1 face): ",
        &r.boundary,
        show_edge,
    );
    detail(
        &mut out,
        "non-manifold edges (3+ faces): ",
        &r.non_manifold,
        show_edge,
    );
    head(&mut out, r.check4(), "4. consistent orientation");
    detail(
        &mut out,
        "directed edge walked by 2+ faces: ",
        &r.misoriented,
        show_edge,
    );
    head(&mut out, r.check5(), "5. watertight");
    head(&mut out, r.check6(), "6. no self-intersections");
    detail(
        &mut out,
        "intersecting faces: ",
        &r.self_intersections,
        |d| format!("{} and {}", d.0, d.1),
    );
    if let Some((n, true)) = r.max_pairs {
        out += &format!(
            "       only the first {n} intersecting pairs were looked for; there are more\n"
        );
    }
    head(&mut out, r.check7(), "7. no pinched vertices");
    detail(
        &mut out,
        "vertices where the surface meets itself at a point: ",
        &r.pinched,
        num,
    );
    head(
        &mut out,
        r.check8(),
        "8. faces point outward (positive enclosed volume)",
    );
    if !r.check8() {
        out += &volume_note(r.volume_sign, r.check5());
    }
    warning(&mut out, "isolated vertices: ", &r.isolated, num);
    if r.faces == 0 {
        out += "warning: the mesh has no faces\n";
    }
    out += &format!("result: {}\n", verdict(r.ok()));
    out
}

fn tet_report_text(path: &str, msh: &Msh, nm: &Names, r: &TetReport) -> String {
    let s = &r.surface;
    let tet = |&k: &usize| nm.tet(k).to_string();
    let node = |&i: &usize| nm.node(i).to_string();
    let face = |f: &Key| f.iter().map(node).collect::<Vec<_>>().join("-");
    let face_tets = |x: &(Key, Vec<usize>)| {
        format!(
            "{} (tets [{}])",
            face(&x.0),
            x.1.iter().map(tet).collect::<Vec<_>>().join(", ")
        )
    };
    let bf = |j: usize| {
        let (t, i) = nm.bface(j);
        format!("tet {t} face {i}")
    };
    let edge = |x: &EdgeFaces| {
        format!(
            "{}-{} ({})",
            nm.node(x.edge.0),
            nm.node(x.edge.1),
            x.faces
                .iter()
                .map(|&j| bf(j))
                .collect::<Vec<_>>()
                .join(", ")
        )
    };
    let mut out = format!(
        "{path}: {} nodes, {} tetrahedra\n",
        msh.vertices.len(),
        msh.tets.len()
    );
    head(&mut out, r.check1(), "T1. node numbers");
    detail(&mut out, "unknown node: tets ", &r.out_of_range, tet);
    detail(&mut out, "repeated node: tets ", &r.repeated_index, tet);
    head(&mut out, r.check2(), "T2. positive volumes");
    detail(&mut out, "flat (volume 0): tets ", &r.flat, tet);
    detail(&mut out, "inverted (volume < 0): tets ", &r.inverted, tet);
    head(&mut out, r.check3(), "T3. no face shared by 3+ tets");
    detail(&mut out, "faces: ", &r.non_conforming, face_tets);
    head(
        &mut out,
        r.check4(),
        "T4. tets on a common face lie on opposite sides",
    );
    detail(&mut out, "faces: ", &r.misoriented, face_tets);
    let t5 = format!(
        "T5. boundary surface ({} faces) closed, consistent, outward, no self-intersections or pinched nodes",
        r.boundary.len()
    );
    head(&mut out, r.check5(), &t5);
    detail(&mut out, "degenerate faces: ", &s.degenerate, |&j| bf(j));
    detail(&mut out, "open edges: ", &s.boundary, edge);
    detail(&mut out, "non-manifold edges: ", &s.non_manifold, edge);
    detail(&mut out, "misoriented edges: ", &s.misoriented, edge);
    detail(
        &mut out,
        "intersecting faces: ",
        &s.self_intersections,
        |d| format!("{} and {}", bf(d.0), bf(d.1)),
    );
    detail(&mut out, "pinched nodes: ", &s.pinched, node);
    if !s.check8() {
        out += &volume_note(s.volume_sign, s.check5());
    }
    warning(&mut out, "unused nodes: ", &r.isolated, node);
    if msh.tets.is_empty() {
        out += "warning: the mesh has no tetrahedra\n";
    }
    out += &format!("result: {}\n", verdict(r.ok()));
    out
}

fn main() -> ExitCode {
    let usage = || {
        eprintln!(
            "usage: certimesh-rs [--json] [--summary] [--max-pairs N] model.obj|model.stl|model.ply|model.msh"
        );
        ExitCode::from(2)
    };
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    // `--max-pairs N` (N ≥ 1): list at most N intersecting pairs
    let mut max_pairs = None;
    while let Some(i) = args.iter().position(|a| a == "--max-pairs") {
        match args.get(i + 1).and_then(|v| v.parse::<usize>().ok()) {
            Some(n) if n > 0 && args[i + 1].bytes().all(|b| b.is_ascii_digit()) => {
                max_pairs = Some(n);
                args.drain(i..i + 2);
            }
            _ => return usage(),
        }
    }
    let json = args.iter().any(|a| a == "--json");
    let summary = args.iter().any(|a| a == "--summary");
    let files: Vec<&String> = args.iter().filter(|a| !a.starts_with("--")).collect();
    let ([path], true) = (
        &files[..],
        args.iter()
            .all(|a| !a.starts_with("--") || a == "--json" || a == "--summary"),
    ) else {
        return usage();
    };
    let path = path.as_str();
    match load_file(path) {
        Err(msg) => {
            if json {
                println!("{}", serde_json::json!({"file": path, "error": msg}));
            } else {
                eprintln!("{path}: error: {msg}");
            }
            ExitCode::from(2)
        }
        Ok(Loaded::Surface(m)) => {
            let r = match max_pairs {
                None => check(&m),
                Some(n) => check_capped(&m, n),
            };
            match (json, summary) {
                (true, false) => println!("{}", pretty(&r.to_json(path), "")),
                (false, false) => print!("{}", report_text(path, &r)),
                (true, true) => {
                    let mut s = summarize(&m, &r);
                    s["file"] = serde_json::json!(path);
                    println!("{}", pretty(&s, ""))
                }
                (false, true) => print!("{path}: {}", summary_text(&summarize(&m, &r))),
            }
            ExitCode::from(if r.ok() { 0 } else { 1 })
        }
        Ok(Loaded::Tet(msh)) => {
            let r = tet_check(&msh);
            let nm = Names {
                msh: &msh,
                origins: &r.origins,
            };
            if json {
                println!("{}", pretty(&r.to_json(path, &nm), ""));
            } else {
                print!("{}", tet_report_text(path, &msh, &nm, &r));
            }
            ExitCode::from(if r.ok() { 0 } else { 1 })
        }
    }
}
