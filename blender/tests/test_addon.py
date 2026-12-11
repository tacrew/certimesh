# SPDX-License-Identifier: GPL-3.0-or-later
"""Run inside Blender with the extension installed and enabled (scripts/build_blender.sh --test)."""
import bmesh
import bpy

from bl_ext.user_default.certimesh import check_object


def fresh(name, build):
    bpy.ops.object.select_all(action="DESELECT")
    mesh = bpy.data.meshes.new(name)
    bm = bmesh.new()
    build(bm)
    bm.to_mesh(mesh)
    bm.free()
    obj = bpy.data.objects.new(name, mesh)
    bpy.context.scene.collection.objects.link(obj)
    bpy.context.view_layer.objects.active = obj
    obj.select_set(True)
    return obj


def cube(bm, offset=(0, 0, 0), size=2.0):
    m = bmesh.ops.create_cube(bm, size=size)
    bmesh.ops.translate(bm, verts=m["verts"], vec=offset)


def counts(r):
    return {k: len(v) for k, v in r["select"].items() if v}


# a quad cube: closed, 12 triangles
o = fresh("cube", cube)
r = check_object(o)
assert r["ok"] and r["faces"] == 12 and counts(r) == {}, counts(r)

# the operator, and the selection of a hole's edges
def holed(bm):
    cube(bm)
    bm.faces.ensure_lookup_table()
    bmesh.ops.delete(bm, geom=[bm.faces[0]], context="FACES_ONLY")
o = fresh("holed", holed)
assert bpy.ops.mesh.certimesh_check() == {"FINISHED"}
r = check_object(o)
assert not r["ok"] and counts(r) == {"boundary": 4}, counts(r)
assert bpy.ops.mesh.certimesh_select(kind="boundary") == {"FINISHED"}
assert o.mode == "EDIT"
bpy.ops.object.mode_set(mode="OBJECT")
assert sum(e.select for e in o.data.edges) == 4

# one flipped face
def flipped(bm):
    cube(bm)
    bm.faces.ensure_lookup_table()
    bmesh.ops.reverse_faces(bm, faces=[bm.faces[2]])
o = fresh("flipped", flipped)
r = check_object(o)
assert counts(r) == {"orientation": 4}, counts(r)

# every face reversed: closed and consistent, but inside out
def inside_out(bm):
    cube(bm)
    bmesh.ops.reverse_faces(bm, faces=list(bm.faces))
o = fresh("inside_out", inside_out)
r = check_object(o)
assert counts(r) == {"outward": 6} and r["checks"]["outward"]["volume_sign"] == -1, counts(r)

# two cubes welded at one corner: closed, but pinched there
def corner(bm):
    cube(bm)
    cube(bm, (2.0, 2.0, 2.0))
    bmesh.ops.remove_doubles(bm, verts=list(bm.verts), dist=1e-6)
o = fresh("corner", corner)
r = check_object(o)
assert len(o.data.vertices) == 15 and counts(r) == {"pinched": 1}, counts(r)
v = r["select"]["pinched"][0]
assert tuple(o.data.vertices[v].co) == (1.0, 1.0, 1.0)

# two overlapping cubes in one mesh: closed but self-intersecting
o = fresh("overlap", lambda bm: (cube(bm), cube(bm, (1.0, 0.5, 0.25))))
r = check_object(o)
assert r["checks"]["watertight"]["ok"] and not r["checks"]["self_intersection"]["ok"]
assert not r["ok"] and 0 < len(r["select"]["self_intersection"]) <= 12

# touching cubes, not welded: the faces meet at x = 1
o = fresh("touching", lambda bm: (cube(bm), cube(bm, (2.0, 0, 0))))
r = check_object(o)
assert not r["checks"]["self_intersection"]["ok"]
# 2^-20 apart (exactly representable in float32): no intersection
o = fresh("apart", lambda bm: (cube(bm), cube(bm, (2.0 + 2.0 ** -20, 0, 0))))
r = check_object(o)
assert r["ok"], counts(r)

# modifiers: a Solidify on an open plane gives a closed shell
def plane(bm):
    bmesh.ops.create_grid(bm, x_segments=3, y_segments=3, size=1.0)
o = fresh("plane", plane)
bm = bmesh.new()
bm.from_mesh(o.data)
blender_boundary = sorted(e.index for e in bm.edges if e.is_boundary)
bm.free()
assert check_object(o)["select"]["boundary"] == blender_boundary and blender_boundary
o.modifiers.new("solid", "SOLIDIFY").thickness = 0.1
r = check_object(o, use_modifiers=True)
assert r["ok"] and r["modifiers_applied"], counts(r)

# an isolated vertex is only a warning
def loose(bm):
    cube(bm)
    bm.verts.new((5, 5, 5))
o = fresh("loose", loose)
r = check_object(o)
assert r["ok"] and counts(r) == {"isolated": 1}

# the proved checker (Lean) is bundled, ran on every object, and agrees with the fast one
import sys
import bl_ext.user_default.certimesh as cmb
assert "certimesh_blender" not in sys.modules  # no names outside the extension's own
assert cmb.checkers.lean_path() is not None
for x in bpy.context.scene.objects:
    if x.type == "MESH":
        for mods in (False, True):
            r = check_object(x, use_modifiers=mods)
            assert r["proved"] is not None and r["proved"]["agrees"], (x.name, mods, r["proved"])
            assert r["proved"]["ok"] == r["ok"]
assert check_object(bpy.data.objects["holed"], verify=False)["proved"] is None

# feedback for language models: world coordinates, Blender indices
o = bpy.data.objects["holed"]
o.location = (10.0, 0.0, 0.0)
bpy.context.view_layer.update()
text = cmb.feedback(o)
print(text)
assert text.startswith('Object "holed" (world coordinates): NG') and "hole or open border" in text, text
assert "around (9.0, 0.0, 0.0)" in text and "volume undefined" in text and "[Blender vertices 0, 1, 2, 3]" in text, text
assert text.split("\n")[1] == "  verified by the proved checker (Lean); the fast checker agrees", text
assert "fast checker only" in cmb.feedback(o, verify=False)
o = bpy.data.objects["inside_out"]
assert "inside out" in cmb.feedback(o)
o.scale = (-1.0, 1.0, 1.0)
bpy.context.view_layer.update()
assert "negative scale" in cmb.feedback(o)
o = bpy.data.objects["plane"]          # has a Solidify modifier: checked as exported
text = cmb.feedback(o)
assert text.startswith('Object "plane" (modifiers applied, world coordinates): OK'), text
assert "NG" in cmb.feedback(o, use_modifiers=False).split("\n")[0]
assert cmb.checkers.headline(check_object(o, use_modifiers=False, verify=False)).startswith("NG: ")
everything = cmb.feedback_all()
assert everything.count("Object ") == sum(1 for x in bpy.context.scene.objects if x.type == "MESH"), everything

assert "Between objects (world coordinates): " in everything, everything

# objects that touch or overlap each other (world coordinates)
A = fresh("A", cube)
B = fresh("B", lambda bm: cube(bm, (1.5, 0.0, 0.0)))      # overlaps A
C = fresh("C", cube)
C.location = (20.0, 0.0, 0.0)
D = fresh("D", cube)
D.location = (22.0, 0.0, 0.0)                              # touches C at x = 21
E = fresh("E", cube)
E.location = (24.0 + 2.0 ** -18, 0.0, 0.0)  # just apart from D (float32 keeps 2^-18 at 24)
G = fresh("G", cube)
G.location, G.scale = (40.0, 0.0, 0.0), (3.0, 3.0, 3.0)    # spans 37..43
F = fresh("F", cube)
F.location, F.scale = (40.0, 0.0, 0.0), (0.5, 0.5, 0.5)    # inside G, surfaces apart
H = fresh("H", cube)
H.location = (42.0, 0.0, 0.0)                              # inside G, touching its wall
bpy.context.view_layer.update()
r = cmb.between_objects([A, B, C, D, E, G, F, H])
assert set(r["pairs"]) == {(0, 1), (2, 3), (5, 7)} and r["proved"]["agrees"], r["pairs"].keys()
assert all(t < 12 and u < 12 for tu in r["pairs"].values() for t, u in tu)
assert r["relation"] == {(0, 1): "cross", (2, 3): "touch", (5, 6): "inside", (5, 7): "inside"}, \
    r["relation"]
assert r["outer"] == {(5, 6): 5, (5, 7): 5}, r["outer"]
text = cmb.feedback_all([G, F, H])
assert "2 pairs of objects: 2 one inside the other" in text, text
assert '- "F" is inside "G": surfaces do not meet, around (40.0, 0.0, 0.0)' in text, text
assert '- "H" is inside "G": ' in text and "triangle pairs" in text.split('"H" is inside')[1], text
for x in (G, F, H):
    bpy.data.objects.remove(x)
assert abs(r["around"][(2, 3)][0] - 21.0) < 1e-9, r["around"]
text = cmb.feedback_all([A, B, C, D, E])
print(text.split("Between")[1])
assert ("Between objects (world coordinates): 2 pairs of objects: 1 overlap (their surfaces "
        "cross), 1 only touch") in text, text
assert '- "A" and "B" overlap (surfaces cross): ' in text, text
assert '- "C" and "D" touch (surfaces meet without crossing): ' in text and "around (21.0, " in text, text
assert "which surfaces meet: verified by the proved checker (Lean)" in text.split("Between")[1]
assert 'of "C"; polygons' in text and "[Blender polygons" in text, text
assert "no two of the 2 objects touch, overlap or nest" in cmb.feedback_all([D, E])
assert "fast checker only" in cmb.feedback_all([D, E], verify=False).split("Between")[1]
for x in (A, B, C, D, E):
    bpy.data.objects.remove(x)

# the same text from an operator, for tools that only run bpy.ops
import contextlib, io
buf = io.StringIO()
with contextlib.redirect_stdout(buf):
    assert bpy.ops.mesh.certimesh_feedback(all=True) == {"FINISHED"}
# (in background mode the operator's report line follows on stdout)
assert buf.getvalue().startswith(everything + "\n"), buf.getvalue()

# the panel draws (with a stand-in layout: background mode has no UI); icons must exist
import types
from bl_ext.user_default.certimesh import CERTIMESH_PT_panel

icons = set(bpy.types.UILayout.bl_rna.functions["label"].parameters["icon"].enum_items.keys())
used = []

class Layout:
    def __getattr__(self, name):
        def call(*a, **k):
            if "icon" in k:
                used.append(k["icon"])
            return Layout()
        return call

o = bpy.data.objects["overlap"]
bpy.context.view_layer.objects.active = o
bpy.ops.mesh.certimesh_check()
CERTIMESH_PT_panel.draw(types.SimpleNamespace(layout=Layout()), bpy.context)
assert used and set(used) <= icons, set(used) - icons
assert "ZOOM_SELECTED" in used  # the list of problems, each with a button that shows it

# show one problem: its elements selected
r = cmb._results["overlap"]
p = r["summary"]["problems"][0]
assert cmb.locate.problem_elements(r, p)[0] == "FACE" and cmb.locate.problem_label(p)
assert bpy.ops.mesh.certimesh_show(index=0) == {"FINISHED"} and o.mode == "EDIT"
bpy.ops.object.mode_set(mode="OBJECT")
assert sorted(f.index for f in o.data.polygons if f.select) == cmb.locate.problem_elements(r, p)[1]
o = bpy.data.objects["holed"]
bpy.context.view_layer.objects.active = o
bpy.ops.mesh.certimesh_check()
assert bpy.ops.mesh.certimesh_show(index=0) == {"FINISHED"}
bpy.ops.object.mode_set(mode="OBJECT")
assert sorted(v.index for v in o.data.vertices if v.select) == [0, 1, 2, 3]
assert bpy.ops.mesh.certimesh_show(index=5) == {"CANCELLED"}
# the 3D views turn to the problem (background mode has no screen: a stand-in one)
rv3d = types.SimpleNamespace(view_location=None, view_distance=None)
area = types.SimpleNamespace(type="VIEW_3D", spaces=types.SimpleNamespace(
    active=types.SimpleNamespace(region_3d=rv3d)), tag_redraw=lambda: None)
cmb.locate.show_problem(types.SimpleNamespace(screen=types.SimpleNamespace(areas=[area])), o,
                      cmb._results["holed"], 0)
bpy.ops.object.mode_set(mode="OBJECT")
assert rv3d.view_location == [9.0, 0.0, 0.0] and rv3d.view_distance == 5.0, vars(rv3d)

# at most MAX_PAIRS intersecting pairs: both checkers stop there, agree, and say so
def two_cubes(bm):
    cube(bm)
    cube(bm, offset=(1, 0.5, 0.25))
cap = cmb.checkers.MAX_PAIRS
cmb.checkers.MAX_PAIRS = 2
try:
    r = check_object(fresh("capped", two_cubes))
finally:
    cmb.checkers.MAX_PAIRS = cap
si = r["checks"]["self_intersection"]
assert len(si["pairs"]) == 2 and si["truncated"] and not cmb.checkers.ok(r), si
assert r["proved"] is None or r["proved"]["agrees"], r["proved"]
assert any(w["kind"] == "pairs_truncated" for w in r["summary"]["warnings"]), r["summary"]["warnings"]

# the panel's way: the proved checker runs beside Blender and its result is taken later
o = fresh("later", lambda bm: cube(bm))
r = check_object(o, verify="later")
run = r["proved_run"]
assert r["proved"] is None and r["proved_note"] == "running" and run is not None, r["proved_note"]
cmb._results[o.name] = r
# while it runs the panel says so, with a stop button
bpy.context.view_layer.objects.active = o
used.clear()
CERTIMESH_PT_panel.draw(types.SimpleNamespace(layout=Layout()), bpy.context)
assert "TIME" in used and set(used) <= icons, used
import time as _t
deadline = _t.monotonic() + 60
while cmb._poll_proved() is not None:
    assert _t.monotonic() < deadline, "the proved checker did not finish"
    _t.sleep(0.05)
assert "proved_run" not in r and r["proved"] == {"ok": True, "agrees": True}, r["proved"]
# a second look at a finished run gives the same result
assert run.poll()["ok"] is True
# stopping a run: the fast checker's result stays, marked as such
r = check_object(o, verify="later")
cmb._results[o.name] = r
cmb._stop_proving(o.name)
assert "proved_run" not in r and r["proved"] is None and r["proved_note"] == "stopped"
assert cmb._poll_proved() is None
cmb._results.clear()

# out of time: the proved checker is stopped and the fast checker's verdict stands, said so
limit = cmb.checkers.PROVED_TIME_LIMIT
cmb.checkers.PROVED_TIME_LIMIT = 1e-6
try:
    r = check_object(fresh("late", cube))
finally:
    cmb.checkers.PROVED_TIME_LIMIT = limit
if cmb.checkers.lean_path() is not None:
    assert r["proved"] is None and "did not finish within" in r["proved_note"], r["proved_note"]
    assert "did not finish" in cmb.checkers.proved_line(r) and cmb.checkers.ok(r)

print("blender add-on tests ok")
