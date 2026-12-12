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
ARCHIVE="lean-$VER-windows.tar.zst"
SHA=$(awk -v name="$ARCHIVE" '$2 == name {print $1}' lean/lean-windows.sha256)
if [ "${#SHA}" -ne 64 ] || ! printf '%s\n' "$SHA" | grep -Eq '^[0-9a-f]{64}$'; then
  echo "Missing or invalid SHA-256 for $ARCHIVE in lean/lean-windows.sha256" >&2
  exit 1
fi
OUT=${OUT:-$HOME/.cache/certimesh-blender/lean-windows/certimesh-lean.exe}
WINTEMP=$(wslpath "$(cd /mnt/c && cmd.exe /c 'echo %TEMP%' | tr -d '\r')")
W="$WINTEMP/certimesh-leanwin"
# Only reuse an installation published after archive verification.
R="$W/$SHA/lean-$VER-windows"

(cd lean && lake build certimesh >/dev/null)
RSP="$ROOT/lean/.lake/build/bin/certimesh.rsp"
# the C file behind every object the Linux link used
SRCS=$(tr ' ' '\n' < "$RSP" | grep '\.o\.export"\?$' | tr -d '"' | sed 's/\.o\.export$//')
STAMP=$( (echo "$VER $SHA"; for f in $SRCS; do cat "$f"; done) | sha256sum | cut -c1-16)
if [ -f "$OUT" ] && [ "$(cat "$OUT.stamp" 2>/dev/null)" = "$STAMP" ]; then
  echo "$OUT is up to date"
  exit 0
fi

mkdir -p "$W"
if [ ! -x "$R/bin/leanc.exe" ]; then
  echo "downloading Lean $VER for Windows"
  (
    stage=$(mktemp -d "$W/download.XXXXXXXX")
    trap 'rm -rf "$stage"' EXIT
    cd "$stage"
    curl -sSfL --proto '=https' -o "$ARCHIVE" \
      "https://github.com/leanprover/lean4/releases/download/v$VER/$ARCHIVE"
    printf '%s  %s\n' "$SHA" "$ARCHIVE" | sha256sum -c -
    tar --zstd -xf "$ARCHIVE"
    test -x "lean-$VER-windows/bin/leanc.exe"
    mkdir -p "$W/$SHA"
    mv -T "lean-$VER-windows" "$R"
  )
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
