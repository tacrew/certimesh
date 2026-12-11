#!/usr/bin/env python3
"""Real meshes against both checkers and against other tools.

For every .stl / .obj file under DIR:
- the Lean and Rust programs must write the same JSON and exit code (as in difftest.py, but on
  real files), and their times are recorded;
- the mesh is read again here (STL welded at exactly equal coordinates, as meshcheck does; plain
  OBJ) and given to trimesh and MeshLab (pymeshlab), whose floating-point answers are compared
  with meshcheck's: edges on two faces, consistent winding, enclosed volume's sign and
  non-manifold vertices; the self-intersecting pairs are compared with CGAL's exact ones
  (libigl's remesh_self_intersections). MeshLab's self-intersection filter is left out: it
  gives different answers on the same input from run to run. Those tools define some things differently
  (and round), so a disagreement is a lead to look at, not a failure.

One JSON line per file goes to --out. Needs trimesh, pymeshlab and libigl (any venv).
Usage: realdata.py DIR [--limit N] [--jobs J] [--out FILE] [--timeout S]
       realdata.py --report FILE
"""
import argparse
import json
import os
import re
import struct
import subprocess
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed

import numpy as np

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
LEAN = os.path.join(ROOT, "lean", ".lake", "build", "bin", "meshcheck")
RUST = os.path.join(ROOT, "rust", "target", "release", "meshcheck-rs")


def weld(corners):
    """Corners (k×3, by face) welded at exactly equal coordinates, numbered in order of first
    appearance; -0 and +0 are one value."""
    c = np.where(corners == 0, 0.0, corners)
    _, first, inv = np.unique(c, axis=0, return_index=True, return_inverse=True)
    order = np.argsort(first)               # unique rows by first appearance
    rank = np.empty_like(order)
    rank[order] = np.arange(len(order))
    return c[np.sort(first)], rank[inv.ravel()].reshape(-1, 3)


def read_stl(path):
    data = open(path, "rb").read()
    if len(data) >= 84:
        n = struct.unpack_from("<I", data, 80)[0]
        if len(data) == 84 + 50 * n:
            rec = np.frombuffer(data, dtype=np.dtype([("n", "<f4", 3), ("v", "<f4", (3, 3)), ("a", "<u2")]),
                                count=n, offset=84)
            return weld(rec["v"].reshape(-1, 3).astype(np.float64))
    nums = re.findall(rb"vertex\s+(\S+)\s+(\S+)\s+(\S+)", data, re.I)
    if len(nums) % 3:
        return None
    v = np.array([[float(x) for x in t] for t in nums], dtype=np.float64)
    return weld(v)


def read_obj(path):
    vs, fs = [], []
    for line in open(path, encoding="utf-8", errors="replace"):
        line = line.split("#")[0]
        t = line.split()
        if not t:
            continue
        if t[0] == "v":
            vs.append([float(x) for x in t[1:4]])
        elif t[0] == "f":
            if len(t) != 4:
                return None
            idx = []
            for item in t[1:]:
                i = int(item.split("/")[0])
                idx.append(i - 1 if i > 0 else len(vs) + i)
            fs.append(idx)
    return np.array(vs, dtype=np.float64).reshape(-1, 3), np.array(fs, dtype=np.int64).reshape(-1, 3)


def run(exe, path, timeout):
    t = time.time()
    try:
        p = subprocess.run([exe, "--json", path], capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return None, None, timeout
    return p.returncode, p.stdout if p.returncode in (0, 1) else (p.stdout + p.stderr)[-300:], time.time() - t


def tools(V, F):
    """What trimesh and MeshLab say about the welded mesh."""
    import pymeshlab
    import trimesh
    out = {}
    tm = trimesh.Trimesh(V, F, process=False, validate=False)
    out["tm_watertight"] = bool(tm.is_watertight)
    out["tm_winding"] = bool(tm.is_winding_consistent)
    out["tm_volume"] = float(tm.volume) if tm.is_watertight else None
    ms = pymeshlab.MeshSet()
    ms.add_mesh(pymeshlab.Mesh(V, F))
    tp = ms.get_topological_measures()
    out["ml_boundary_edges"] = tp["boundary_edges"]
    out["ml_nm_edges"] = tp["non_two_manifold_edges"]
    out["ml_nm_vertices"] = tp["non_two_manifold_vertices"]
    return out


def cgal_pairs(V, F):
    """Intersecting face pairs (1-based, sorted) by CGAL's exact kernel, through libigl."""
    import igl.copyleft.cgal as cg
    _, _, IF, _, _ = cg.remesh_self_intersections(V, F, detect_only=True, cutoff=10**9)
    return sorted({tuple(sorted((int(a) + 1, int(b) + 1))) for a, b in IF})


def one(path, timeout):
    rec = {"file": os.path.basename(path), "bytes": os.path.getsize(path)}
    (lc, lo, lt), (rc, ro, rt) = run(LEAN, path, timeout), run(RUST, path, timeout)
    rec.update(lean_s=round(lt, 2), rust_s=round(rt, 2), lean_exit=lc, rust_exit=rc)
    rec["same"] = (lc, lo) == (rc, ro)
    if rc not in (0, 1):
        rec["error"] = ro if rc is not None else "timeout"
        return rec
    j = json.loads(ro)
    c = j["checks"]
    rec.update(
        vertices=j["vertices"], faces=j["faces"], ok=j["ok"],
        c1=c["indices"]["ok"], c2=c["degenerate"]["ok"], deg=len(c["degenerate"]["faces"]),
        boundary=len(c["edges"]["boundary"]), non_manifold=len(c["edges"]["non_manifold"]),
        c4=c["orientation"]["ok"], si_pairs=len(c["self_intersection"]["pairs"]),
        si_faces=len({k for p in c["self_intersection"]["pairs"] for k in p}),
        pinched=len(c["pinched_vertices"]["vertices"]), sign=c["outward"]["volume_sign"],
        watertight=c["watertight"]["ok"])
    try:
        m = read_stl(path) if path.lower().endswith(".stl") else read_obj(path)
    except (ValueError, IndexError, OSError) as e:
        m = None
    if m is None or len(m[1]) != j["faces"] or (path.lower().endswith(".stl") and len(m[0]) != j["vertices"]):
        rec["reader"] = "differs"
        return rec
    t = time.time()
    try:
        rec.update(tools(*m))
        if len(m[1]) <= 200000 and c["indices"]["ok"]:
            ours = {tuple(p) for p in c["self_intersection"]["pairs"]}
            theirs = set(cgal_pairs(*m))
            rec["cg_pairs"] = len(theirs)
            rec["cg_only_ours"] = sorted(ours - theirs)[:10]
            rec["cg_only_theirs"] = sorted(theirs - ours)[:10]
    except Exception as e:  # the other tools' failures are recorded, not ours
        rec["tools_error"] = repr(e)[:200]
    rec["tools_s"] = round(time.time() - t, 2)
    return rec


def report(path):
    """Counts and examples from a results file."""
    from collections import Counter
    rs = [json.loads(l) for l in open(path)]
    print(f"{len(rs)} files")
    print("Lean != Rust:", [r["file"] for r in rs if not r.get("same", True)
                            and (r.get("lean_exit") or 0) >= 0 and (r.get("rust_exit") or 0) >= 0
                            and r.get("lean_exit") is not None and r.get("rust_exit") is not None][:20])
    print("killed (Lean, Rust; e.g. out of memory):",
          [r["file"] for r in rs if (r.get("lean_exit") or 0) < 0],
          [r["file"] for r in rs if (r.get("rust_exit") or 0) < 0])
    print("timed out (Lean, Rust):", [r["file"] for r in rs if r.get("lean_exit", 0) is None],
          [r["file"] for r in rs if r.get("rust_exit", 0) is None])
    print("crashes:", [r for r in rs if "crash" in r][:5])
    errs = Counter()
    for r in rs:
        if "error" in r:
            e = r["error"] if r["error"] == "timeout" else json.loads(r["error"])["error"] \
                if r["error"].startswith("{") else r["error"]
            errs[re.sub(r"\d+", "N", e)[:90]] += 1
    print("not read / timeouts:", sum(errs.values()))
    for e, n in errs.most_common(15):
        print(f"  {n:5d}  {e}")
    ok = [r for r in rs if "ok" in r]
    print(f"checked: {len(ok)}, OK {sum(r['ok'] for r in ok)}, NG {sum(not r['ok'] for r in ok)}")
    why = Counter()
    for r in ok:
        if not r["ok"]:
            why[tuple(k for k, bad in (("indices", not r["c1"]), ("degenerate", not r["c2"]),
                                         ("boundary", r["boundary"]), ("non-manifold", r["non_manifold"]),
                                         ("orientation", not r["c4"]), ("self-intersection", r["si_pairs"]),
                                         ("pinched", r["pinched"]),
                                         ("not outward", r["watertight"] and r["sign"] <= 0)) if bad)] += 1
    print("NG because (most common combinations):")
    for k, n in why.most_common(12):
        print(f"  {n:5d}  {', '.join(k) or '?'}")
    slow = sorted(ok, key=lambda r: -r["lean_s"])[:8]
    print("slowest (Lean s, Rust s, faces):", [(r["file"], r["lean_s"], r["rust_s"], r["faces"]) for r in slow])
    t = [r for r in ok if "tm_watertight" in r and r["c1"]]
    def cmp(name, ours, theirs, rows):
        d = [r for r in rows if ours(r) != theirs(r)]
        print(f"{name}: {len(rows)} compared, {len(d)} differ; e.g. "
              + ", ".join(f"{r['file']} (ours {ours(r)}, theirs {theirs(r)})" for r in d[:6]))
        return d
    cmp("edges on two faces vs trimesh watertight", lambda r: not r["boundary"] and not r["non_manifold"],
        lambda r: r["tm_watertight"], t)
    cmp("boundary edges vs MeshLab", lambda r: r["boundary"], lambda r: r["ml_boundary_edges"], t)
    cmp("consistent orientation vs trimesh winding", lambda r: r["c4"], lambda r: r["tm_winding"],
        [r for r in t if not r["non_manifold"]])
    vol = [r for r in t if r["watertight"] and r.get("tm_volume") is not None and abs(r["tm_volume"]) > 1e-9]
    cmp("volume sign vs trimesh", lambda r: r["sign"], lambda r: (r["tm_volume"] > 0) - (r["tm_volume"] < 0), vol)
    cg = [r for r in ok if "cg_pairs" in r]
    d = [r for r in cg if r["cg_only_ours"] or r["cg_only_theirs"]]
    print(f"self-intersecting pairs vs CGAL (exact): {len(cg)} compared, {len(d)} differ; "
          f"only ours in {sum(1 for r in d if r['cg_only_ours'])}, only CGAL in "
          f"{sum(1 for r in d if r['cg_only_theirs'])}; e.g. "
          + ", ".join(f"{r['file']} ours-only {r['cg_only_ours'][:2]} cgal-only {r['cg_only_theirs'][:2]}" for r in d[:8]))
    cmp("pinched vertices vs MeshLab non-manifold vertices", lambda r: r["pinched"] > 0,
        lambda r: r["ml_nm_vertices"] > 0, [r for r in t if not r["non_manifold"]])


def main():
    if "--report" in sys.argv:
        return report(sys.argv[sys.argv.index("--report") + 1])
    ap = argparse.ArgumentParser()
    ap.add_argument("dir")
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) // 4))
    ap.add_argument("--out", default="realdata.jsonl")
    ap.add_argument("--timeout", type=float, default=600)
    a = ap.parse_args()
    files = sorted(os.path.join(a.dir, f) for f in os.listdir(a.dir) if f.lower().endswith((".stl", ".obj")))
    done = set()
    if os.path.exists(a.out):
        done = {json.loads(l)["file"] for l in open(a.out)}
    files = [f for f in files if os.path.basename(f) not in done]
    if a.limit:
        files = files[: a.limit]
    with open(a.out, "a") as out, ProcessPoolExecutor(a.jobs) as ex:
        futs = {ex.submit(one, f, a.timeout): f for f in files}
        for k, fu in enumerate(as_completed(futs), 1):
            try:
                rec = fu.result()
            except Exception as e:
                rec = {"file": os.path.basename(futs[fu]), "crash": repr(e)[:300]}
            out.write(json.dumps(rec) + "\n")
            out.flush()
            if rec.get("lean_exit", 0) is None or rec.get("rust_exit", 0) is None:
                print("TIMEOUT", rec["file"], flush=True)
            elif min(rec.get("lean_exit") or 0, rec.get("rust_exit") or 0) < 0:
                print("KILLED", rec["file"], flush=True)
            elif not rec.get("same", True):
                print("LEAN != RUST", rec["file"], flush=True)
            if k % 200 == 0:
                print(f"{k}/{len(files)}", flush=True)


if __name__ == "__main__":
    main()
