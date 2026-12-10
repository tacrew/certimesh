#!/usr/bin/env python3
"""Run the Lean checker on tests/*.obj and tests/*.msh and compare with tests/expected.json.
Usage: scripts/run_tests.py [--large]   (--large also times a 100 000-face torus)"""
import json, os, subprocess, sys, tempfile, time

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
EXE = os.path.join(ROOT, "lean", ".lake", "build", "bin", "meshcheck")
if "--rust" in sys.argv:
    EXE = os.path.join(ROOT, "rust", "target", "release", "meshcheck-rs")
CHECKS = ["indices", "degenerate", "edges", "orientation", "watertight", "self_intersection"]
TET_CHECKS = ["indices", "volume", "faces", "orientation", "boundary"]

def get(obj, path):
    for k in path.split("."):
        obj = obj[k]
    return obj

def main():
    expected = json.load(open(os.path.join(ROOT, "tests", "expected.json")))
    failed = 0
    for name, exp in expected.items():
        if name.startswith("_"):
            continue
        if name.endswith(".msh") and "--rust" in sys.argv:
            continue  # the Rust version does not read MSH yet
        file = name if name.endswith(".msh") else name + ".obj"
        checks = TET_CHECKS if name.endswith(".msh") else CHECKS
        p = subprocess.run([EXE, "--json", os.path.join(ROOT, "tests", file)],
                           capture_output=True, text=True)
        problems = []
        if p.returncode != exp["exit"]:
            problems.append(f"exit {p.returncode}, expected {exp['exit']}")
        out = json.loads(p.stdout)
        if exp["exit"] == 2:
            if "error" not in out:
                problems.append("no error reported")
        else:
            got = [out["checks"][c]["ok"] for c in checks]
            if got != exp["checks"]:
                problems.append(f"verdicts {got}, expected {exp['checks']}")
            if out["ok"] != all(exp["checks"]):
                problems.append(f"ok {out['ok']}")
            for k, v in exp.items():
                if k in ("exit", "checks"):
                    continue
                if get(out, k) != v:
                    problems.append(f"{k} = {get(out, k)}, expected {v}")
        print(("FAIL " if problems else "ok   ") + name + ("".join("\n     " + s for s in problems)))
        failed += bool(problems)
    if "--large" in sys.argv:
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "torus.obj")
            subprocess.run([sys.executable, os.path.join(ROOT, "scripts", "make_tests.py"), "--large", path], check=True)
            t = time.time()
            p = subprocess.run([EXE, "--json", path], capture_output=True, text=True)
            dt = time.time() - t
            out = json.loads(p.stdout)
            good = p.returncode == 0 and out["faces"] == 100000
            print(("ok   " if good else "FAIL ") + f"torus 100000 faces: exit {p.returncode}, {dt:.1f} s")
            failed += not good
    print(f"{failed} failed")
    sys.exit(1 if failed else 0)

if __name__ == "__main__":
    main()
