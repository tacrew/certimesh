# SPDX-License-Identifier: GPL-3.0-or-later
"""Screenshots for the extensions listing: Suzanne with a sphere joined in, checked; then one
intersection shown. Run by scripts/screenshots.sh, which starts Blender in a hidden X server
(the UI with --enable-event-simulate, to click the sidebar tab) and the extension installed."""
import os
import subprocess
import sys

import bpy
import mathutils

OUT = os.environ["SHOTS"]
cmb = sys.modules["bl_ext.user_default.certimesh"]
step = [0]

def view3d():
    w = bpy.context.window_manager.windows[0]
    for a in w.screen.areas:
        if a.type == "VIEW_3D":
            return w, a, [r for r in a.regions if r.type == "WINDOW"][0], [r for r in a.regions if r.type == "UI"][0]

def shot(name):
    subprocess.run(["ffmpeg", "-loglevel", "error", "-y", "-f", "x11grab", "-draw_mouse", "0", "-video_size", "1600x1000",
                    "-i", os.environ["DISPLAY"], "-frames:v", "1", os.path.join(OUT, name)], check=True)
    print("shot", name, flush=True)

def tick():
    w, a, reg, ui = view3d()
    s = step[0]; step[0] += 1
    if s == 0:
        for o in list(bpy.data.objects):
            bpy.data.objects.remove(o)
        bpy.ops.mesh.primitive_monkey_add()
        o = bpy.context.active_object
        bpy.ops.mesh.primitive_uv_sphere_add(radius=0.45, location=(0.55, -0.35, 0.55))
        sph = bpy.context.active_object
        bpy.ops.object.select_all(action="DESELECT")
        o.select_set(True); sph.select_set(True)
        bpy.context.view_layer.objects.active = o
        with bpy.context.temp_override(window=w, area=a, region=reg):
            bpy.ops.object.join()
        sp = a.spaces[0]
        sp.show_region_ui = True
        sp.overlay.show_stats = False
        # click the sidebar's Certimesh tab (needs --enable-event-simulate)
        for t, v in (("MOUSEMOVE", "NOTHING"), ("LEFTMOUSE", "PRESS"), ("LEFTMOUSE", "RELEASE"), ("MOUSEMOVE", "NOTHING")):
            w.event_simulate(type=t, value=v, x=1300, y=1000 - 335)
        with bpy.context.temp_override(window=w, area=a, region=reg):
            bpy.ops.view3d.view_axis(type="FRONT")
            bpy.ops.view3d.view_all()
            bpy.ops.mesh.certimesh_check()
        return 0.5
    if s < 60 and cmb._results[bpy.context.active_object.name].get("proved_run"):
        return 0.5
    if s < 61:
        step[0] = 62
        rot = a.spaces[0].region_3d
        rot.view_rotation = mathutils.Euler((1.1, 0, 0.6)).to_quaternion()
        rot.view_distance = 5.0
        return 1.0
    if s == 62:
        shot("1-panel.png")
        o = bpy.context.active_object
        probs = cmb._results[o.name]["summary"]["problems"]
        i = next(i for i, p in enumerate(probs) if p["check"] == 6)
        with bpy.context.temp_override(window=w, area=a, region=reg):
            bpy.ops.mesh.certimesh_show(index=i)
        a.spaces[0].region_3d.view_distance *= 2.2
        return 1.0
    if s == 63:
        shot("2-show-problem.png")
        with bpy.context.temp_override(window=w, area=a, region=reg):
            bpy.ops.object.mode_set(mode="OBJECT")
            bpy.ops.mesh.certimesh_feedback()
        bpy.ops.wm.quit_blender()
    return 0.5

bpy.app.timers.register(tick, first_interval=2.0)
