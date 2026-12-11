//! `meshcheck-rs [--json] model.obj|model.stl|model.ply|model.msh`: same output and exit codes as the Lean CLI.

use meshcheck_core::check::EdgeFaces;
use meshcheck_core::tet::{Key, Names};
use meshcheck_core::{
    Msh, Report, TetReport, check, check_capped, parse_msh, parse_obj, parse_ply, parse_stl,
    summarize, summary_text, tet_check,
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
    out += &format!("[{}] 1. vertex numbers\n", verdict(r.check1()));
    if !r.out_of_range.is_empty() {
        out += &format!(
            "       out of range: faces {}\n",
            show_list(&r.out_of_range, num)
        );
    }
    if !r.repeated_index.is_empty() {
        out += &format!(
            "       repeated vertex: faces {}\n",
            show_list(&r.repeated_index, num)
        );
    }
    out += &format!("[{}] 2. no degenerate faces\n", verdict(r.check2()));
    if !r.degenerate.is_empty() {
        out += &format!(
            "       degenerate: faces {}\n",
            show_list(&r.degenerate, num)
        );
    }
    out += &format!(
        "[{}] 3. every edge on exactly 2 faces\n",
        verdict(r.check3())
    );
    if !r.boundary.is_empty() {
        out += &format!(
            "       boundary edges (1 face): {}\n",
            show_list(&r.boundary, show_edge)
        );
    }
    if !r.non_manifold.is_empty() {
        out += &format!(
            "       non-manifold edges (3+ faces): {}\n",
            show_list(&r.non_manifold, show_edge)
        );
    }
    out += &format!("[{}] 4. consistent orientation\n", verdict(r.check4()));
    if !r.misoriented.is_empty() {
        out += &format!(
            "       directed edge walked by 2+ faces: {}\n",
            show_list(&r.misoriented, show_edge)
        );
    }
    out += &format!("[{}] 5. watertight\n", verdict(r.check5()));
    out += &format!("[{}] 6. no self-intersections\n", verdict(r.check6()));
    if !r.self_intersections.is_empty() {
        out += &format!(
            "       intersecting faces: {}\n",
            show_list(&r.self_intersections, |d| format!("{} and {}", d.0, d.1))
        );
    }
    if let Some((n, true)) = r.max_pairs {
        out += &format!(
            "       only the first {n} intersecting pairs were looked for; there are more\n"
        );
    }
    out += &format!("[{}] 7. no pinched vertices\n", verdict(r.check7()));
    if !r.pinched.is_empty() {
        out += &format!(
            "       vertices where the surface meets itself at a point: {}\n",
            show_list(&r.pinched, num)
        );
    }
    out += &format!(
        "[{}] 8. faces point outward (positive enclosed volume)\n",
        verdict(r.check8())
    );
    if !r.check8() {
        out += &volume_note(r.volume_sign, r.check5());
    }
    if !r.isolated.is_empty() {
        out += &format!(
            "warning: isolated vertices: {}\n",
            show_list(&r.isolated, num)
        );
    }
    if r.faces == 0 {
        out += "warning: the mesh has no faces\n";
    }
    out += &format!("result: {}\n", verdict(r.ok()));
    out
}

fn tet_report_text(path: &str, msh: &Msh, nm: &Names, r: &TetReport) -> String {
    let s = &r.surface;
    let tets = |l: &[usize]| show_list(l, |&k| nm.tet(k).to_string());
    let face = |f: &Key| {
        f.iter()
            .map(|&i| nm.node(i).to_string())
            .collect::<Vec<_>>()
            .join("-")
    };
    let face_tets = |x: &(Key, Vec<usize>)| {
        format!(
            "{} (tets [{}])",
            face(&x.0),
            x.1.iter()
                .map(|&k| nm.tet(k).to_string())
                .collect::<Vec<_>>()
                .join(", ")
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
    out += &format!("[{}] T1. node numbers\n", verdict(r.check1()));
    if !r.out_of_range.is_empty() {
        out += &format!("       unknown node: tets {}\n", tets(&r.out_of_range));
    }
    if !r.repeated_index.is_empty() {
        out += &format!("       repeated node: tets {}\n", tets(&r.repeated_index));
    }
    out += &format!("[{}] T2. positive volumes\n", verdict(r.check2()));
    if !r.flat.is_empty() {
        out += &format!("       flat (volume 0): tets {}\n", tets(&r.flat));
    }
    if !r.inverted.is_empty() {
        out += &format!("       inverted (volume < 0): tets {}\n", tets(&r.inverted));
    }
    out += &format!("[{}] T3. no face shared by 3+ tets\n", verdict(r.check3()));
    if !r.non_conforming.is_empty() {
        out += &format!(
            "       faces: {}\n",
            show_list(&r.non_conforming, face_tets)
        );
    }
    out += &format!(
        "[{}] T4. tets on a common face lie on opposite sides\n",
        verdict(r.check4())
    );
    if !r.misoriented.is_empty() {
        out += &format!("       faces: {}\n", show_list(&r.misoriented, face_tets));
    }
    out += &format!(
        "[{}] T5. boundary surface ({} faces) closed, consistent, outward, no self-intersections or pinched nodes\n",
        verdict(r.check5()),
        r.boundary.len()
    );
    if !s.degenerate.is_empty() {
        out += &format!(
            "       degenerate faces: {}\n",
            show_list(&s.degenerate, |&j| bf(j))
        );
    }
    if !s.boundary.is_empty() {
        out += &format!("       open edges: {}\n", show_list(&s.boundary, edge));
    }
    if !s.non_manifold.is_empty() {
        out += &format!(
            "       non-manifold edges: {}\n",
            show_list(&s.non_manifold, edge)
        );
    }
    if !s.misoriented.is_empty() {
        out += &format!(
            "       misoriented edges: {}\n",
            show_list(&s.misoriented, edge)
        );
    }
    if !s.self_intersections.is_empty() {
        out += &format!(
            "       intersecting faces: {}\n",
            show_list(&s.self_intersections, |d| format!(
                "{} and {}",
                bf(d.0),
                bf(d.1)
            ))
        );
    }
    if !s.pinched.is_empty() {
        out += &format!(
            "       pinched nodes: {}\n",
            show_list(&s.pinched, |&i| nm.node(i).to_string())
        );
    }
    if !s.check8() {
        out += &volume_note(s.volume_sign, s.check5());
    }
    if !r.isolated.is_empty() {
        out += &format!(
            "warning: unused nodes: {}\n",
            show_list(&r.isolated, |&i| nm.node(i).to_string())
        );
    }
    if msh.tets.is_empty() {
        out += "warning: the mesh has no tetrahedra\n";
    }
    out += &format!("result: {}\n", verdict(r.ok()));
    out
}

/// A parsed input file.
enum Loaded {
    Surface(meshcheck_core::Mesh),
    Tet(Msh),
}

/// Read a mesh from `bytes`, the format chosen by the extension of `name` (case ignored):
/// `.stl`, `.ply`, `.msh`, anything else OBJ.
fn load_bytes(name: &str, bytes: Vec<u8>) -> Result<Loaded, String> {
    let ext = name.to_lowercase();
    if ext.ends_with(".stl") {
        return parse_stl(&bytes).map(Loaded::Surface);
    }
    if ext.ends_with(".ply") {
        return parse_ply(&bytes).map(Loaded::Surface);
    }
    let text = String::from_utf8(bytes).map_err(|e| e.to_string())?;
    if ext.ends_with(".msh") {
        parse_msh(&text).map(Loaded::Tet)
    } else {
        parse_obj(&text).map(Loaded::Surface)
    }
}

fn load(path: &str) -> Result<Loaded, String> {
    load_bytes(path, std::fs::read(path).map_err(|e| e.to_string())?)
}

fn main() -> ExitCode {
    let usage = || {
        eprintln!(
            "usage: meshcheck-rs [--json] [--summary] [--max-pairs N] model.obj|model.stl|model.ply|model.msh"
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
    match load(path) {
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
