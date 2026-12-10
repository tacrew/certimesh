//! `meshcheck-rs [--json] model.obj`: same output and exit codes as the Lean CLI.

use meshcheck_core::check::EdgeFaces;
use meshcheck_core::tet::{Key, Names};
use meshcheck_core::{Msh, Report, TetReport, check, parse_msh, parse_obj, tet_check};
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

fn verdict(b: bool) -> &'static str {
    if b { "OK" } else { "NG" }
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
        "[{}] T5. boundary surface ({} faces) closed, consistent, no self-intersections\n",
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

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let json = args.iter().any(|a| a == "--json");
    let files: Vec<&String> = args.iter().filter(|a| *a != "--json").collect();
    let [path] = files[..] else {
        eprintln!("usage: meshcheck-rs [--json] model.obj|model.msh");
        return ExitCode::from(2);
    };
    let fail = |msg: String| {
        if json {
            println!("{}", serde_json::json!({"file": path, "error": msg}));
        } else {
            eprintln!("{path}: error: {msg}");
        }
        ExitCode::from(2)
    };
    let text = match std::fs::read(path)
        .map_err(|e| e.to_string())
        .and_then(|b| String::from_utf8(b).map_err(|e| e.to_string()))
    {
        Ok(t) => t,
        Err(e) => return fail(e),
    };
    if path.ends_with(".msh") {
        return match parse_msh(&text) {
            Err(e) => fail(e),
            Ok(msh) => {
                let r = tet_check(&msh);
                let nm = Names {
                    msh: &msh,
                    origins: &r.origins,
                };
                if json {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&r.to_json(path, &nm)).unwrap()
                    );
                } else {
                    print!("{}", tet_report_text(path, &msh, &nm, &r));
                }
                ExitCode::from(if r.ok() { 0 } else { 1 })
            }
        };
    }
    match parse_obj(&text) {
        Err(e) => fail(e),
        Ok(m) => {
            let r = check(&m);
            if json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&r.to_json(path)).unwrap()
                );
            } else {
                print!("{}", report_text(path, &r));
            }
            ExitCode::from(if r.ok() { 0 } else { 1 })
        }
    }
}
