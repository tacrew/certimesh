#!/usr/bin/env python3
"""The checkers' JSON with awkward file names: quotes, backslashes, non-ASCII, control
characters. Both must write valid JSON naming the file exactly, and the same bytes.
Usage: scripts/test_json_names.py"""
import json, os, shutil, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = os.path.join(ROOT, "lean", ".lake", "build", "bin", "meshcheck")
RUST = os.path.join(ROOT, "rust", "target", "release", "meshcheck-rs")
NAMES = ['plain.obj', 'quo"te.obj', 'back\\slash.obj', 'ünïcödé 立方体.obj', 'tab\there.obj',
         'new\nline.obj', 'ctrl\x01\x1f.obj', 'del\x7f.obj']

bad = 0
with tempfile.TemporaryDirectory() as d:
    for name in NAMES:
        path = os.path.join(d, name)
        shutil.copy(os.path.join(ROOT, "tests", "cube.obj"), path)
        outs = []
        for exe in (LEAN, RUST):
            p = subprocess.run([exe, "--json", path], capture_output=True)
            try:
                j = json.loads(p.stdout.decode("utf-8"))
                good = j["file"] == path and j["ok"] is True and p.returncode == 0
            except (ValueError, KeyError):
                good = False
            if not good:
                bad += 1
                print(f"FAIL {os.path.basename(exe)} {name!r}: {p.stdout[:200]!r}")
            outs.append(p.stdout)
        if outs[0] != outs[1]:
            bad += 1
            print(f"FAIL {name!r}: Lean and Rust write different JSON")
print(f"{len(NAMES)} names, {bad} failures")
sys.exit(1 if bad else 0)
