#!/bin/bash
# SPDX-License-Identifier: GPL-3.0-or-later
# Under WSL: build the Windows Lean program and check that it writes exactly what the Linux one
# does (JSON, text and exit code) on every test file.
set -e
cd "$(dirname "$0")/.."
ROOT=$(pwd)
scripts/build_lean_windows.sh >/dev/null
EXE="$HOME/.cache/certimesh-blender/lean-windows/certimesh-lean.exe"
WINTEMP=$(wslpath "$(cmd.exe /c echo %TEMP% 2>/dev/null | tr -d '\r')")
D="$WINTEMP/certimesh-compare"
rm -rf "$D" && mkdir -p "$D"
trap 'rm -rf "$D"' EXIT
cp tests/*.obj tests/*.stl tests/*.msh "$D/" && cp "$EXE" "$D/"
cd "$D"
n=0; bad=0
for f in *.obj *.stl *.msh; do
  for flag in --json ""; do
    a=$("$ROOT/lean/.lake/build/bin/certimesh" $flag "$f" 2>&1; echo "exit $?")
    b=$(./certimesh-lean.exe $flag "$f" 2>&1 | tr -d '\r'; echo "exit ${PIPESTATUS[0]}")
    n=$((n + 1))
    [ "$a" = "$b" ] || { bad=$((bad + 1)); echo "DIFF $f $flag"; }
  done
done
echo "$n runs, $bad differences"
[ "$bad" = 0 ]
