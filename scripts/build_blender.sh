#!/bin/sh
# SPDX-License-Identifier: GPL-3.0-or-later
# Build the Blender extension: one zip per platform (Linux x64, Windows x64) in blender/dist/,
# each with the fast checker (the certimesh wheel) and the proved checker (the Lean program,
# bin/certimesh-lean[.exe]) for that platform. The Windows program comes from
# scripts/build_lean_windows.sh. With --test, install each zip into every Blender found and run
# blender/tests/test_addon.py there (headless).
#
# Blenders: $BLENDERS (space-separated paths), else ~/.cache/certimesh-blender/blender-*/blender
# and, under WSL, ~/.cache/certimesh-blender/windows/blender-*/blender.exe (a link to a folder
# on a Windows drive). The Windows wheel is cross-built with zig (pip package ziglang).
set -e
cd "$(dirname "$0")/.."
ROOT=$(pwd)
CACHE="$HOME/.cache/certimesh-blender"
BLENDERS=${BLENDERS:-$(ls -d "$CACHE"/blender-*/blender "$CACHE"/windows/blender-*/blender.exe 2>/dev/null || true)}
BUILDER=$(for b in $BLENDERS; do case "$b" in *.exe) ;; *) echo "$b" ;; esac; done | sort -V | tail -1)
BUILDER=${BUILDER:-$(command -v blender || true)}
[ -x "$BUILDER" ] || { echo "no Linux Blender to build with: set BLENDERS"; exit 1; }
scripts/setup_python.sh -r scripts/requirements-zig.txt
export PATH="$ROOT/.venv/bin:$PATH"
BUILD=$(mktemp -d)
trap 'rm -rf "$BUILD"' EXIT
rustup target list --installed | grep -q x86_64-pc-windows-gnu || rustup target add x86_64-pc-windows-gnu
(cd rust/python &&
  maturin build -q --release --zig --compatibility manylinux2014 -o "$BUILD/wheels" >/dev/null &&
  maturin build -q --release --zig --target x86_64-pc-windows-gnu -i python3.11 -o "$BUILD/wheels" >/dev/null)
# the proved checker for each platform
(cd lean && PATH="$HOME/.elan/bin:$PATH" lake build certimesh >/dev/null)
mkdir -p "$BUILD/lean"
strip -o "$BUILD/lean/certimesh-lean" lean/.lake/build/bin/certimesh
scripts/build_lean_windows.sh
cp "$HOME/.cache/certimesh-blender/lean-windows/certimesh-lean.exe" "$BUILD/lean/"
VERSION=$(sed -n 's/^version = "\(.*\)"/\1/p' blender/certimesh/blender_manifest.toml)
# Blender keeps an installed wheel whose file name is unchanged, so an update of the extension
# would keep the old fast checker: the wheel's version must move with the extension's.
PYVERSION=$(sed -n 's/^version = "\(.*\)"/\1/p' rust/python/pyproject.toml)
[ "$PYVERSION" = "$VERSION" ] || { echo "version $VERSION in blender_manifest.toml but $PYVERSION in rust/python/pyproject.toml: keep them equal"; exit 1; }
rm -rf blender/dist && mkdir -p blender/dist
for P in linux_x64 windows_x64; do
  S="$BUILD/src-$P"
  cp -r blender/certimesh "$S"
  rm -rf "$S/__pycache__"
  cp LICENSE "$S/"
  mkdir "$S/wheels" "$S/bin"
  case $P in
    linux_x64) cp "$BUILD"/wheels/*manylinux*.whl "$S/wheels/"; cp "$BUILD/lean/certimesh-lean" "$S/bin/" ;;
    windows_x64) cp "$BUILD"/wheels/*win_amd64.whl "$S/wheels/"; cp "$BUILD/lean/certimesh-lean.exe" "$S/bin/" ;;
  esac
  WHEELS=$(cd "$S" && ls wheels/*.whl | sed 's#^#"./#; s#$#"#' | paste -sd, -)
  PLAT=$(echo $P | tr _ -)
  sed -i "s#^wheels = \[\]#wheels = [$WHEELS]#; s#^platforms = \[\]#platforms = [\"$PLAT\"]#" "$S/blender_manifest.toml"
  "$BUILDER" -b --factory-startup --command extension build \
    --source-dir "$S" --output-filepath "blender/dist/certimesh-$VERSION-$P.zip"
done
ls -la blender/dist
[ "$1" = "--test" ] || exit 0
for B in $BLENDERS; do
  echo "== $B"
  case "$B" in
    *.exe)  # Windows Blender under WSL: copy the zip and the test next to it
      ZIP=$(ls blender/dist/*windows_x64.zip)
      W=$(dirname "$B")/../certimesh-test
      rm -rf "$W" && mkdir -p "$W"
      cp "$ZIP" "$W/addon.zip" && cp blender/tests/test_addon.py "$W/"
      WIN=$(wslpath -w "$W")
      export BLENDER_USER_RESOURCES="$WIN\\user" WSLENV=BLENDER_USER_RESOURCES
      (
        trap 'rm -rf "$W"' EXIT
        # Preserve Blender's exit status even if it printed the success marker.
        "$B" -b --command extension install-file -r user_default -e "$WIN\\addon.zip"
        log="$BUILD/windows-test.log"
        "$B" -b --python-exit-code 1 --python "$WIN\\test_addon.py" >"$log" 2>&1 ||
          { status=$?; cat "$log" >&2; exit "$status"; }
        tr -d '\r' <"$log"
        grep -Fq "blender add-on tests ok" "$log" || { echo "FAILED on $B"; exit 1; }
      )
      ;;
    *)
      export BLENDER_USER_RESOURCES="$BUILD/user-$(basename "$(dirname "$B")")"
      "$B" -b --command extension install-file -r user_default -e "$(ls blender/dist/*linux_x64.zip)"
      "$B" -b --python-exit-code 1 --python blender/tests/test_addon.py
      ;;
  esac
done
