# SPDX-License-Identifier: GPL-3.0-or-later
"""Time and peak memory of certimesh and other mesh checkers on the same files, each run in its
own process (one at a time), so that the peak resident memory (ru_maxrss) is that tool's.

Tools:
  rust      certimesh-rs --json FILE (reading the file included)
  lean      the proved checker, --json FILE (reading the file included)
  cm        certimesh's Python module on arrays in memory (all eight checks)
  cgal      CGAL's exact self-intersection test through libigl (detect only)
  meshlab   pymeshlab: self-intersecting faces + topological measures (boundary, non-manifold)
  trimesh   trimesh: watertight, winding consistent, volume (no self-intersection test)

For the in-memory tools the time excludes reading the file; the memory includes the arrays.
Run in a venv with numpy, libigl, pymeshlab, trimesh and the certimesh wheel:
    python scripts/bench_tools.py DIR [--sample N] [--seed S] [--largest K] [--timeout T] > out.jsonl
    python scripts/bench_tools.py --report out.jsonl
"""
import json
import os
import random
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
TOOLS = ["rust", "lean", "cm", "cgal", "meshlab", "trimesh"]


def worker(tool, path):
    """Runs in a child process: prints {"s": seconds, "out": a short result}."""
    from realdata import read_obj, read_stl
    V, F = (read_stl if path.lower().endswith(".stl") else read_obj)(path)
    # import first: the time is the work alone
    if tool == "cm":
        import certimesh as cm
        v, f = V, F  # numpy arrays, as the other in-memory tools take them
    elif tool == "cgal":
        import igl.copyleft.cgal as cg
    elif tool == "meshlab":
        import pymeshlab
    elif tool == "trimesh":
        import trimesh
    # the work's own memory: reset the peak (Linux clear_refs 5) once the arrays are in, and
    # report how far it rises above that
    import gc
    gc.collect()
    with open("/proc/self/clear_refs", "w") as fh:
        fh.write("5")
    rss0 = status_kb("VmRSS")
    t = time.perf_counter()
    if tool == "cm":
        r = cm.check(v, f, base=0)
        out = len(r["checks"]["self_intersection"]["pairs"])
    elif tool == "cgal":
        _, _, IF, _, _ = cg.remesh_self_intersections(V, F, detect_only=True, cutoff=10**9)
        out = int(len(IF))
    elif tool == "meshlab":
        ms = pymeshlab.MeshSet()
        ms.add_mesh(pymeshlab.Mesh(V, F))
        ms.compute_selection_by_self_intersections_per_face()
        n = int(ms.current_mesh().selected_face_number())
        topo = ms.get_topological_measures()
        out = [n, topo.get("boundary_edges"), topo.get("non_two_manifold_edges")]
    elif tool == "trimesh":
        m = trimesh.Trimesh(V, F, process=False)
        out = [bool(m.is_watertight), bool(m.is_winding_consistent), float(m.volume)]
    s = time.perf_counter() - t
    print(json.dumps({"s": s, "out": out, "work_mb": (status_kb("VmHWM") - rss0) / 1024}))


def status_kb(key):
    with open("/proc/self/status") as fh:
        return next(int(l.split()[1]) for l in fh if l.startswith(key + ":"))


def measure(tool, path, timeout):
    if tool in ("rust", "lean"):
        from realdata import LEAN, RUST
        cmd = [RUST if tool == "rust" else LEAN, "--json", path]
    else:
        cmd = [sys.executable, os.path.abspath(__file__), "--worker", tool, path]
    t = time.perf_counter()
    # /usr/bin/time reports this child's own peak resident memory
    p = subprocess.Popen(["/usr/bin/time", "-f", "MAXRSS %M"] + cmd, stdout=subprocess.PIPE,
                         stderr=subprocess.PIPE, text=True)
    try:
        out, err = p.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        p.kill()
        subprocess.run(["pkill", "-P", str(p.pid)], check=False)
        p.wait()
        return {"timeout": True}
    wall = time.perf_counter() - t
    rss_kb = next((int(l.split()[1]) for l in err.splitlines() if l.startswith("MAXRSS ")), None)
    code = next((int(l.split()[-1]) for l in err.splitlines()
                 if l.startswith("Command exited with non-zero status")), 0)
    rec = {"exit": code}
    if tool in ("rust", "lean"):
        rec["s"] = round(wall, 3)
    elif code == 0 and out.strip():
        j = json.loads(out.strip().splitlines()[-1])
        rec["s"], rec["out"] = round(j["s"], 3), j["out"]
        rec["work_mb"] = round(j["work_mb"], 1)
    if rss_kb is not None:
        rec["mb"] = round(rss_kb / 1024, 1)
    return rec


def report(path):
    rs = [json.loads(l) for l in open(path)]
    print(f"{len(rs)} files")
    for t in TOOLS:
        xs = [r for r in rs if t in r and "s" in r[t]]
        if not xs:
            continue
        s = sorted(r[t]["s"] for r in xs)
        mb = sorted(r[t]["mb"] for r in xs if "mb" in r[t])
        tot = sum(s)
        to = sum(1 for r in rs if r.get(t, {}).get("timeout"))
        print(f"{t:8s} files {len(xs):4d}  total {tot:9.1f} s  median {s[len(s)//2]:7.3f} s  "
              f"max {s[-1]:8.1f} s  median {mb[len(mb)//2] if mb else 0:7.1f} MB  "
              f"max {mb[-1] if mb else 0:8.1f} MB  timeouts {to}")
    big = sorted(rs, key=lambda r: -r.get("faces", 0))[:12]
    print("largest files (seconds / MB):")
    for r in big:
        cells = "  ".join(f"{t} {r[t].get('s', 'T/O' if r[t].get('timeout') else '-')}/{r[t].get('mb', '-')}"
                          for t in TOOLS if t in r)
        print(f"  {r['file']} {r['faces']} faces: {cells}")


def main():
    if "--worker" in sys.argv:
        i = sys.argv.index("--worker")
        worker(sys.argv[i + 1], sys.argv[i + 2])
        return
    if "--report" in sys.argv:
        report(sys.argv[sys.argv.index("--report") + 1])
        return
    args = sys.argv[1:]
    opt = lambda k, d: type(d)(args[args.index(k) + 1]) if k in args else d
    d = args[0]
    timeout = opt("--timeout", 300.0)
    files = sorted(f for f in os.listdir(d) if f.lower().endswith((".stl", ".obj")))
    pick = random.Random(opt("--seed", 1)).sample(files, min(opt("--sample", 100), len(files)))
    k = opt("--largest", 0)
    if k:
        pick += [f for f in sorted(files, key=lambda f: -os.path.getsize(os.path.join(d, f)))[:k]
                 if f not in pick]
    tools = opt("--tools", ",".join(TOOLS)).split(",")
    for f in pick:
        path = os.path.join(d, f)
        rec = {"file": f, "bytes": os.path.getsize(path)}
        from realdata import read_obj, read_stl
        try:
            rec["faces"] = int(len((read_stl if f.lower().endswith(".stl") else read_obj)(path)[1]))
        except Exception as e:  # noqa: BLE001
            print(json.dumps({**rec, "unreadable": repr(e)}), flush=True)
            continue
        for t in tools:
            rec[t] = measure(t, path, timeout)
        print(json.dumps(rec), flush=True)


if __name__ == "__main__":
    main()
