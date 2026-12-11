#!/bin/sh
# SPDX-License-Identifier: GPL-3.0-or-later
# Build the proved checker (the Lean `certimesh` program) for Windows x64, under WSL.
#
# Lake turns the Lean code into C on Linux; that C does not depend on the platform. It is
# compiled and linked here by the Windows Lean toolchain's own `leanc.exe` (run through WSL),
# exactly as Lake would on Windows. The toolchain is downloaded once into the Windows temp
# folder (nothing is installed). Output: $OUT, by default
# ~/.cache/certimesh-blender/lean-windows/certimesh-lean.exe; rebuilt only when the C changes.
set -e
cd "$(dirname "$0")/.."
ROOT=$(pwd)
export PATH="$HOME/.elan/bin:$PATH"
VER=$(sed 's/.*:v//' lean/lean-toolchain)
OUT=${OUT:-$HOME/.cache/certimesh-blender/lean-windows/certimesh-lean.exe}
WINTEMP=$(wslpath "$(cd /mnt/c && cmd.exe /c 'echo %TEMP%' | tr -d '\r')")
W="$WINTEMP/certimesh-leanwin"
R="$W/lean-$VER-windows"

(cd lean && lake build certimesh >/dev/null)
RSP="$ROOT/lean/.lake/build/bin/certimesh.rsp"
# the C file behind every object the Linux link used
SRCS=$(tr ' ' '\n' < "$RSP" | grep '\.o\.export"\?$' | tr -d '"' | sed 's/\.o\.export$//')
STAMP=$( (echo "$VER"; for f in $SRCS; do cat "$f"; done) | sha256sum | cut -c1-16)
if [ -f "$OUT" ] && [ "$(cat "$OUT.stamp" 2>/dev/null)" = "$STAMP" ]; then
  echo "$OUT is up to date"
  exit 0
fi

mkdir -p "$W"
if [ ! -x "$R/bin/leanc.exe" ]; then
  echo "downloading Lean $VER for Windows"
  curl -sSfL -o "$W/lean.tar.zst" \
    "https://github.com/leanprover/lean4/releases/download/v$VER/lean-$VER-windows.tar.zst"
  (cd "$W" && tar --zstd -xf lean.tar.zst && rm lean.tar.zst)
fi

rm -rf "$W/src" "$W/obj" && mkdir -p "$W/src" "$W/obj"
i=0
for f in $SRCS; do cp "$f" "$W/src/$i.c"; i=$((i + 1)); done
echo "compiling $i C files for Windows"
# no -DLEAN_EXPORTING: an executable exports nothing (Windows allows at most 65535 exports)
(cd "$W" && ls src | sed 's/\.c$//' |
  xargs -P "$(nproc)" -I{} "$R/bin/leanc.exe" -c -O3 -DNDEBUG -o obj/{}.o src/{}.c)
(cd "$W" && ls obj | sed 's|^|obj/|' > objs.rsp && "$R/bin/leanc.exe" -s -o certimesh.exe @objs.rsp)
mkdir -p "$(dirname "$OUT")"
cp "$W/certimesh.exe" "$OUT"
echo "$STAMP" > "$OUT.stamp"
rm -rf "$W/src" "$W/obj"
echo "built $OUT"
