#!/bin/sh
# Build, check the proofs' axioms, and run every test. Usage: scripts/check_all.sh [--large]
set -e
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
(cd lean && lake build && lake build meshcheck binary64dump)
echo "== axioms (expect only propext, Classical.choice, Quot.sound)"
(cd lean && lake env lean Tools/Axioms.lean)
if grep -rnw "sorry\|admit\|axiom" lean/MeshCheck; then echo "found sorry/admit/axiom"; exit 1; fi
echo "== mesh tests"
python3 scripts/run_tests.py "$@"
echo "== decimal -> double rounding vs Python"
python3 scripts/test_binary64.py 20000
