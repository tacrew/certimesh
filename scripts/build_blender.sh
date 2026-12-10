#!/bin/sh
# Build the Blender extension: one zip per platform (Linux x64, Windows x64) in blender/dist/,
# each with the meshcheck wheel for that platform. With --test, install each zip into every
# Blender found and run blender/tests/test_addon.py there (headless).
#
# Blenders: $BLENDERS (space-separated paths), else ~/.cache/meshcheck-blender/blender-*/blender
# and, under WSL, ~/.cache/meshcheck-blender/windows/blender-*/blender.exe (a link to a folder
# on a Windows drive). The Windows wheel is cross-built with zig (pip package ziglang).
set -e
cd "$(dirname "$0")/.."
ROOT=$(pwd)
CACHE="$HOME/.cache/meshcheck-blender"
BLENDERS=${BLENDERS:-$(ls -d "$CACHE"/blender-*/blender "$CACHE"/windows/blender-*/blender.exe 2>/dev/null || true)}
BUILDER=$(for b in $BLENDERS; do case "$b" in *.exe) ;; *) echo "$b" ;; esac; done | sort -V | tail -1)
BUILDER=${BUILDER:-$(command -v blender || true)}
[ -x "$BUILDER" ] || { echo "no Linux Blender to build with: set BLENDERS"; exit 1; }
if [ ! -x .venv/bin/maturin ]; then python3 -m venv .venv && .venv/bin/pip -q install maturin numpy; fi
[ -x .venv/bin/python-zig ] || .venv/bin/pip -q install ziglang
export PATH="$ROOT/.venv/bin:$PATH"
BUILD=$(mktemp -d)
trap 'rm -rf "$BUILD"' EXIT
rustup target list --installed | grep -q x86_64-pc-windows-gnu || rustup target add x86_64-pc-windows-gnu
(cd rust/python &&
  maturin build -q --release --zig --compatibility manylinux2014 -o "$BUILD/wheels" >/dev/null &&
  maturin build -q --release --zig --target x86_64-pc-windows-gnu -i python3.10 -o "$BUILD/wheels" >/dev/null)
cp -r blender/meshcheck "$BUILD/src"
rm -rf "$BUILD/src/__pycache__"
cp LICENSE "$BUILD/src/"
mkdir "$BUILD/src/wheels"
cp "$BUILD"/wheels/*.whl "$BUILD/src/wheels/"
WHEELS=$(cd "$BUILD/src" && ls wheels/*.whl | sed 's#^#"./#; s#$#"#' | paste -sd, -)
sed -i "s#^wheels = \[\]#wheels = [$WHEELS]#; s#^platforms = \[\]#platforms = [\"linux-x64\", \"windows-x64\"]#" "$BUILD/src/blender_manifest.toml"
rm -rf blender/dist && mkdir -p blender/dist
"$BUILDER" -b --factory-startup --command extension build --split-platforms \
  --source-dir "$BUILD/src" --output-dir blender/dist
ls blender/dist
[ "$1" = "--test" ] || exit 0
for B in $BLENDERS; do
  echo "== $B"
  case "$B" in
    *.exe)  # Windows Blender under WSL: copy the zip and the test next to it
      ZIP=$(ls blender/dist/*windows_x64.zip)
      W=$(dirname "$B")/../meshcheck-test
      rm -rf "$W" && mkdir -p "$W"
      cp "$ZIP" "$W/addon.zip" && cp blender/tests/test_addon.py "$W/"
      WIN=$(wslpath -w "$W")
      export BLENDER_USER_RESOURCES="$WIN\\user" WSLENV=BLENDER_USER_RESOURCES
      "$B" -b --command extension install-file -r user_default -e "$WIN\\addon.zip" | tr -d '\r'
      OUT=$("$B" -b --python-exit-code 1 --python "$WIN\\test_addon.py" 2>&1 | tr -d '\r')
      rm -rf "$W"
      echo "$OUT"
      echo "$OUT" | grep -q "blender add-on tests ok" || { echo "FAILED on $B"; exit 1; }
      ;;
    *)
      export BLENDER_USER_RESOURCES="$BUILD/user-$(basename "$(dirname "$B")")"
      "$B" -b --command extension install-file -r user_default -e "$(ls blender/dist/*linux_x64.zip)"
      "$B" -b --python-exit-code 1 --python blender/tests/test_addon.py
      ;;
  esac
done
