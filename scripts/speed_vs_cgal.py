"""Time meshcheck (Rust CLI, and the Lean program) against CGAL's exact self-intersection test
(libigl's remesh_self_intersections with detect_only) on the same files, one at a time.

"cgal_s" and "mem_s" (meshcheck's Python module, all eight checks) both start from arrays in
memory; "rust_s" / "lean_s" are the command-line programs, reading the file included.

Run (in a venv with libigl and numpy):
    python scripts/speed_vs_cgal.py DIR [--sample N] [--seed S] [--lean] [--timeout T] > out.jsonl
"""
import argparse
import json
import os
import random
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(__file__))
from realdata import LEAN, RUST, read_obj, read_stl  # noqa: E402


def timed(cmd, timeout):
    t = time.perf_counter()
    try:
        p = subprocess.run(cmd, capture_output=True, timeout=timeout)
        return round(time.perf_counter() - t, 3), p.returncode
    except subprocess.TimeoutExpired:
        return None, None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("dir")
    ap.add_argument("--sample", type=int, default=0)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--timeout", type=float, default=600)
    a = ap.parse_args()
    files = sorted(f for f in os.listdir(a.dir) if f.lower().endswith((".stl", ".obj")))
    if a.sample:
        files = random.Random(a.seed).sample(files, min(a.sample, len(files)))
    import igl.copyleft.cgal as cg
    import meshcheck as mc
    for f in files:
        path = os.path.join(a.dir, f)
        try:
            V, F = (read_stl if f.lower().endswith(".stl") else read_obj)(path)
        except Exception as e:  # noqa: BLE001
            print(json.dumps({"file": f, "unreadable": repr(e)}), flush=True)
            continue
        rec = {"file": f, "faces": int(len(F))}
        rec["rust_s"], rec["rust_exit"] = timed([RUST, "--json", path], a.timeout)
        if a.lean:
            rec["lean_s"], rec["lean_exit"] = timed([LEAN, "--json", path], a.timeout)
        vl, fl = V.tolist(), F.tolist()
        t = time.perf_counter()
        r = mc.check(vl, fl, base=0)
        rec["mem_s"] = round(time.perf_counter() - t, 3)
        rec["pairs"] = len(r["checks"]["self_intersection"]["pairs"])
        t = time.perf_counter()
        _, _, IF, _, _ = cg.remesh_self_intersections(V, F, detect_only=True, cutoff=10**9)
        rec["cgal_s"] = round(time.perf_counter() - t, 3)
        rec["cgal_pairs"] = int(len(IF))
        print(json.dumps(rec), flush=True)


if __name__ == "__main__":
    main()
