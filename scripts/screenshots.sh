#!/bin/sh
# SPDX-License-Identifier: GPL-3.0-or-later
# Remake blender/screenshots/*.png: Blender's UI in a hidden X server (xvfb-run; nothing opens on
# the desktop), with the built Linux extension installed in a throwaway profile. Needs ffmpeg.
# Usage: scripts/screenshots.sh [blender]   (default: the newest under ~/.cache/certimesh-blender)
set -e
ROOT=$(cd "$(dirname "$0")/.." && pwd)
B=${1:-$(ls -d "$HOME"/.cache/certimesh-blender/blender-*-linux-x64/blender | sort -V | tail -1)}
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
mkdir -m 700 "$T/run"
export BLENDER_USER_RESOURCES="$T/res" XDG_RUNTIME_DIR="$T/run" SHOTS="$ROOT/blender/screenshots"
unset WAYLAND_DISPLAY DISPLAY
"$B" -b --factory-startup --command extension install-file -r user_default -e \
  "$ROOT"/blender/dist/certimesh-*-linux_x64.zip >/dev/null
# opening a file keeps the splash screen away
"$B" -b --python-expr "import bpy; bpy.ops.wm.save_as_mainfile(filepath='$T/start.blend')" >/dev/null
xvfb-run -a -s "-screen 0 1600x1000x24" "$B" --enable-event-simulate --window-geometry 0 0 1600 1000 \
  "$T/start.blend" --python "$ROOT/blender/tests/screenshots.py" 2>&1 | grep "^shot"
