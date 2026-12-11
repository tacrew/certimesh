#!/usr/bin/env python3
"""Real meshes against both checkers and against other tools.

For every .stl / .obj file under DIR:
- the Lean and Rust programs must write the same JSON and exit code (as in difftest.py, but on
  real files), and their times are recorded;
- the mesh is read again here (STL welded at exactly equal coordinates, as meshcheck does; plain
  OBJ) and given to trimesh and MeshLab (pymeshlab), whose floating-point answers are compared
  with meshcheck's: edges on two faces, consistent winding, enclosed volume's sign,
  self-intersecting faces and non-manifold vertices. Those tools define some things differently
  (and round), so a disagreement is a lead to look at, not a failure.

One JSON line per file goes to --out. Needs trimesh and pymeshlab (any venv).
Usage: realdata.py DIR [--limit N] [--jobs J] [--out FILE] [--timeout S]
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
    if len(F) <= 300000:
        ms.compute_selection_by_self_intersections_per_face()
        out["ml_si_faces"] = ms.current_mesh().selected_face_number()
    return out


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
    try:
        rec.update(tools(*m))
    except Exception as e:  # the other tools' failures are recorded, not ours
        rec["tools_error"] = repr(e)[:200]
    return rec


def main():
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
            if not rec.get("same", True):
                print("LEAN != RUST", rec["file"], flush=True)
            if k % 200 == 0:
                print(f"{k}/{len(files)}", flush=True)


if __name__ == "__main__":
    main()
