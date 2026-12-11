#!/bin/sh
# SPDX-License-Identifier: GPL-3.0-or-later
# Build everything, check the proofs' axioms, and run every test.
# Usage: scripts/check_all.sh [--large]
set -e
cd "$(dirname "$0")/.."
ROOT=$(pwd)
export PATH="$HOME/.elan/bin:$PATH"
(cd lean && lake build && lake build certimesh binary64dump)
echo "== the checker program links no Mathlib (or any other package)"
if grep -q "/packages/" lean/.lake/build/bin/certimesh.rsp; then echo "certimesh links a package"; exit 1; fi
echo "== axioms (expect only propext, Classical.choice, Quot.sound)"
(cd lean && lake env lean Tools/Axioms.lean)
if grep -rnw "sorry\|admit\|axiom" lean/Certimesh; then echo "found sorry/admit/axiom"; exit 1; fi
echo "== mesh tests (Lean)"
python3 scripts/run_tests.py "$@"
echo "== mesh tests (Rust)"
(cd rust && cargo build --release -q)
python3 scripts/run_tests.py --rust
echo "== decimal -> double rounding vs Python"
python3 scripts/test_binary64.py 20000
echo "== Rust"
(cd rust && cargo test -q --release 2>&1 | grep "test result" | grep -v " 0 passed" && cargo clippy -q --release --all-targets -- -D warnings)
echo "== Lean vs Rust"
python3 scripts/difftest.py 2000 --seed "$(date +%s)"
echo "== metamorphic: renumbered, reordered, moved, scaled, mirrored, reversed meshes"
python3 scripts/metamorphic.py 1000 --seed 3
echo "== JSON with awkward file names (Lean and Rust)"
python3 scripts/test_json_names.py
if command -v cmd.exe >/dev/null 2>&1 && command -v wslpath >/dev/null 2>&1; then
  echo "== the Windows Lean program vs the Linux one"
  scripts/compare_windows.sh
fi
echo "== C API"
cc -Wall -o rust/target/smoke rust/capi/examples/smoke.c -Irust/capi/include -Lrust/target/release -l:libcertimesh.a -lm -lpthread -ldl
(cd rust/capi/examples && "$ROOT/rust/target/smoke")
echo "== Python"
if [ ! -x .venv/bin/maturin ]; then python3 -m venv .venv && .venv/bin/pip -q install maturin numpy; fi
rm -f rust/target/wheels/certimesh-*.whl
(cd rust/python && "$ROOT/.venv/bin/maturin" build -q --release -o "$ROOT/rust/target/wheels" >/dev/null)
.venv/bin/pip -q install --force-reinstall --no-deps rust/target/wheels/certimesh-*.whl
.venv/bin/python rust/python/tests/test_certimesh.py
echo "== Blender add-on"
if command -v blender >/dev/null || ls "$HOME"/.cache/certimesh-blender/blender-*/blender >/dev/null 2>&1; then
  scripts/build_blender.sh --test > rust/target/blender-test.log 2>&1 || { tail -30 rust/target/blender-test.log; echo "Blender add-on tests failed"; exit 1; }
  grep -E "^== |tests ok" rust/target/blender-test.log
else
  echo "skipped (no Blender; set BLENDER or install it)"
fi
