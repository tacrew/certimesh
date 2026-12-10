#!/bin/sh
# Build the Blender extension zip (add-on + the meshcheck wheel for this platform) into
# blender/dist/, and optionally test it in headless Blender.
# Usage: scripts/build_blender.sh [--test]     (BLENDER=path/to/blender, else found on PATH
#        or in ~/.cache/meshcheck-blender/)
set -e
cd "$(dirname "$0")/.."
ROOT=$(pwd)
BLENDER=${BLENDER:-$(command -v blender || ls -d "$HOME"/.cache/meshcheck-blender/blender-*/blender 2>/dev/null | tail -1)}
[ -x "$BLENDER" ] || { echo "Blender not found: set BLENDER"; exit 1; }
if [ ! -x .venv/bin/maturin ]; then python3 -m venv .venv && .venv/bin/pip -q install maturin numpy; fi
BUILD=$(mktemp -d)
trap 'rm -rf "$BUILD"' EXIT
(cd rust/python && "$ROOT/.venv/bin/maturin" build -q --release -o "$BUILD/wheels-out" >/dev/null)
cp -r blender/meshcheck "$BUILD/src"
rm -rf "$BUILD/src/__pycache__"
mkdir "$BUILD/src/wheels"
cp "$BUILD"/wheels-out/*.whl "$BUILD/src/wheels/"
WHEEL=$(basename "$BUILD"/src/wheels/*.whl)
case "$WHEEL" in
  *manylinux*x86_64*) PLATFORM=linux-x64 ;;
  *macosx*arm64*) PLATFORM=macos-arm64 ;;
  *macosx*x86_64*) PLATFORM=macos-x64 ;;
  *win_amd64*) PLATFORM=windows-x64 ;;
  *) echo "unknown platform for $WHEEL"; exit 1 ;;
esac
sed -i "s#^wheels = \[\]#wheels = [\"./wheels/$WHEEL\"]#; s#^platforms = \[\]#platforms = [\"$PLATFORM\"]#" "$BUILD/src/blender_manifest.toml"
mkdir -p blender/dist
"$BLENDER" -b --factory-startup --command extension build --source-dir "$BUILD/src" --output-dir blender/dist
if [ "$1" = "--test" ]; then
  ZIP=$(ls -t blender/dist/meshcheck-*.zip | head -1)
  export BLENDER_USER_RESOURCES="$BUILD/user"
  "$BLENDER" -b --command extension install-file -r user_default -e "$ZIP"
  "$BLENDER" -b --python-exit-code 1 --python blender/tests/test_addon.py
fi
