"""End to end: the extension's verdicts against the bundled Lean program reading what Blender's
own STL exporter writes for the same objects.

The extension reads the mesh through the Python API (`loop_triangles`, the stored float32
coordinates), writes its own OBJ for the Lean program and compares with the Rust wheel. Blender's
binary STL exporter is an independent route to the same triangles: it applies the modifiers and
triangulates in C++, and stores the float32 coordinates exactly. Objects get many shapes,
modifiers, conversions and edits; their transforms are applied first, so that local coordinates
(what the extension checks) are the world coordinates (what the exporter writes).

STL welds corners at exactly equal positions, so objects with distinct vertices at one position
(an unwelded seam) may differ in topology; their verdicts are not compared, only counted.

Run: blender -b --python blender/tests/e2e_stl.py -- [N] [SEED] [CASE]
(with CASE, only writes that case's evaluated mesh to e2e-SEED-CASE.obj; the Lean program may
take up to the extension's PROVED_TIME_LIMIT per object, after which the case is counted as
"out of time" and not compared)
"""
import json
import os
import random
import subprocess
import sys
import tempfile
import time

import bpy
import numpy as np

mcb = __import__("bl_ext.user_default.meshcheck", fromlist=["checkers"])

args = sys.argv[sys.argv.index("--") + 1:] if "--" in sys.argv else []
N = int(args[0]) if args else 200
SEED = int(args[1]) if len(args) > 1 else 1
DUMP = int(args[2]) if len(args) > 2 else None  # write this case's mesh as OBJ and stop
r = random.Random(SEED)
LEAN = mcb.checkers.lean_path()
TMP = tempfile.mkdtemp(prefix="meshcheck-e2e-")


def add_shape():
    k = r.randrange(12)
    ops = bpy.ops
    if k == 0:
        ops.mesh.primitive_cube_add(size=r.choice([1, 2, 0.01, 100]))
    elif k == 1:
        ops.mesh.primitive_uv_sphere_add(segments=r.choice([3, 8, 32, 64]), ring_count=r.choice([2, 4, 16]))
    elif k == 2:
        ops.mesh.primitive_ico_sphere_add(subdivisions=r.randrange(1, 5))
    elif k == 3:
        ops.mesh.primitive_cylinder_add(vertices=r.choice([3, 5, 32, 128]),
                                        end_fill_type=r.choice(["NGON", "TRIFAN", "NOTHING"]))
    elif k == 4:
        ops.mesh.primitive_cone_add(vertices=r.choice([3, 16, 64]), radius2=r.choice([0, 0, 0.5]),
                                    end_fill_type=r.choice(["NGON", "TRIFAN", "NOTHING"]))
    elif k == 5:
        ops.mesh.primitive_torus_add(major_segments=r.choice([3, 12, 48]), minor_segments=r.choice([3, 12]),
                                     minor_radius=r.choice([0.25, 0.9, 1.2]))  # 1.2: self-crossing
    elif k == 6:
        ops.mesh.primitive_monkey_add()
    elif k == 7:
        ops.mesh.primitive_grid_add(x_subdivisions=r.randrange(2, 10), y_subdivisions=r.randrange(2, 10))
    elif k == 8:
        ops.object.text_add()
        o = bpy.context.active_object
        o.data.body = r.choice(["Ag", "8", "%&@", "OBJ"])
        o.data.extrude = r.choice([0, 0.1])
        ops.object.convert(target="MESH")
    elif k == 9:
        ops.object.metaball_add(type=r.choice(["BALL", "CAPSULE", "CUBE"]))
        ops.object.convert(target="MESH")
    elif k == 10:
        ops.curve.primitive_bezier_circle_add()
        o = bpy.context.active_object
        o.data.extrude = r.choice([0.1, 0.5])
        o.data.bevel_depth = r.choice([0, 0.05])
        o.data.fill_mode = r.choice(["FULL", "BOTH"]) if o.data.dimensions == "3D" else "BOTH"
        ops.object.convert(target="MESH")
    else:
        ops.mesh.primitive_circle_add(vertices=r.choice([3, 12]), fill_type=r.choice(["NGON", "TRIFAN"]))
    return bpy.context.active_object


def add_modifiers(o):
    for _ in range(r.choice([0, 0, 1, 1, 2, 3])):
        t = r.choice(["SUBSURF", "BEVEL", "SOLIDIFY", "MIRROR", "ARRAY", "TRIANGULATE", "DECIMATE",
                      "REMESH", "WELD", "DISPLACE", "SCREW", "BOOLEAN", "WIREFRAME", "SMOOTH"])
        m = o.modifiers.new(t, t)
        if t == "SUBSURF":
            m.levels = r.choice([1, 2])
        elif t == "BEVEL":
            m.width = r.choice([0.05, 0.3, 2.0])  # 2.0 overlaps itself
            m.segments = r.choice([1, 3])
        elif t == "SOLIDIFY":
            m.thickness = r.choice([0.05, -0.2, 1.5])
        elif t == "MIRROR":
            m.use_clip = r.random() < 0.5
            m.use_mirror_merge = r.random() < 0.5
        elif t == "ARRAY":
            m.count = r.choice([2, 3])
            m.relative_offset_displace[0] = r.choice([1.0, 0.5, 0.999])
            m.use_merge_vertices = r.random() < 0.5
        elif t == "DECIMATE":
            m.ratio = r.choice([0.1, 0.5])
        elif t == "REMESH":
            m.mode = r.choice(["VOXEL", "SHARP", "BLOCKS"])
            m.voxel_size = 0.2
            m.octree_depth = 4
        elif t == "WELD":
            m.merge_threshold = r.choice([0.001, 0.3])
        elif t == "DISPLACE":
            m.strength = r.choice([0.1, 1.0])
        elif t == "SCREW":
            m.steps = r.choice([4, 16])
            m.screw_offset = r.choice([0, 0.5])
        elif t == "BOOLEAN":
            bpy.ops.mesh.primitive_cube_add(size=1, location=[r.uniform(-1, 1) for _ in range(3)])
            c = bpy.context.active_object
            c.hide_viewport = True
            m.object = c
            m.operation = r.choice(["UNION", "DIFFERENCE", "INTERSECT"])
            m.solver = r.choice(["EXACT", "FLOAT"]) if bpy.app.version < (5, 0, 0) else r.choice(["EXACT", "FLOAT", "MANIFOLD"])
            bpy.context.view_layer.objects.active = o
        elif t == "WIREFRAME":
            m.thickness = r.choice([0.02, 0.3])
        elif t == "SMOOTH":
            m.factor = 2.0
            m.iterations = r.choice([5, 30])


def edit(o):
    """Random edits on the mesh itself."""
    me = o.data
    k = r.randrange(8)
    if k == 0 and len(me.vertices):
        co = np.empty(len(me.vertices) * 3, dtype=np.float32)
        me.vertices.foreach_get("co", co)
        co += np.array([r.choice([0, 1e-7, 0.01, 0.3]) * r.uniform(-1, 1) for _ in co], dtype=np.float32)
        me.vertices.foreach_set("co", co)
    elif k == 1 and len(me.polygons):
        import bmesh
        bm = bmesh.new(); bm.from_mesh(me)
        bm.faces.ensure_lookup_table()
        bmesh.ops.delete(bm, geom=[bm.faces[r.randrange(len(bm.faces))]], context="FACES_ONLY")
        bm.to_mesh(me); bm.free()
    elif k == 2:
        import bmesh
        bm = bmesh.new(); bm.from_mesh(me)
        bmesh.ops.reverse_faces(bm, faces=bm.faces[:] if r.random() < 0.5 else bm.faces[: len(bm.faces) // 2])
        bm.to_mesh(me); bm.free()
    elif k == 3:
        import bmesh
        bm = bmesh.new(); bm.from_mesh(me)
        bmesh.ops.split_edges(bm, edges=bm.edges[: max(1, len(bm.edges) // 4)])  # unwelded seams
        bm.to_mesh(me); bm.free()
    elif k == 4:
        import bmesh
        bm = bmesh.new(); bm.from_mesh(me)
        bmesh.ops.remove_doubles(bm, verts=bm.verts[:], dist=r.choice([1e-5, 0.2]))
        bm.to_mesh(me); bm.free()
    me.update()


def stl_check(o):
    """The Lean program's JSON for Blender's binary STL of the object (modifiers applied)."""
    for x in bpy.context.selected_objects:
        x.select_set(False)
    o.select_set(True)
    bpy.context.view_layer.objects.active = o
    path = os.path.join(TMP, "e2e.stl")
    bpy.ops.wm.stl_export(filepath=path, ascii_format=False, export_selected_objects=True,
                          apply_modifiers=True, global_scale=1.0, use_scene_unit=False,
                          forward_axis="Y", up_axis="Z")
    try:
        p = subprocess.run([LEAN, "--json", path], capture_output=True, text=True,
                           timeout=mcb.checkers.PROVED_TIME_LIMIT)
    except subprocess.TimeoutExpired:
        return None, None
    return p.returncode, (json.loads(p.stdout) if p.returncode in (0, 1) else p.stdout + p.stderr)


def coincident(o):
    """Whether two distinct used vertices of the evaluated mesh share a position."""
    dg = bpy.context.evaluated_depsgraph_get()
    ev = o.evaluated_get(dg)
    me = ev.to_mesh()
    try:
        me.calc_loop_triangles()
        co = np.empty(len(me.vertices) * 3, dtype=np.float32)
        me.vertices.foreach_get("co", co)
        t = np.empty(len(me.loop_triangles) * 3, dtype=np.int64)
        me.loop_triangles.foreach_get("vertices", t)
        used = np.unique(t)
        pts = co.reshape(-1, 3)[used]
        pts = np.where(pts == 0, 0, pts)  # -0 and +0 are one position
        return len(np.unique(pts, axis=0)) < len(pts)
    finally:
        ev.to_mesh_clear()


def summary_of(j):
    c = j["checks"]
    return {
        "ok": j["ok"],
        "watertight": c["watertight"]["ok"],
        "self_intersection": bool(c["self_intersection"]["pairs"]),
        "pinched": bool(c["pinched_vertices"]["vertices"]),
        "volume_sign": c["outward"]["volume_sign"] if c["watertight"]["ok"] else None,
        "faces": j.get("faces"),
    }


bad, compared, dup, stats = 0, 0, 0, {}
for case in range(N):
    for x in list(bpy.data.objects):
        bpy.data.objects.remove(x)
    o = add_shape()
    if r.random() < 0.4:
        edit(o)
    o.location = [r.choice([0, 0, 0.5, 1e3]) for _ in range(3)]
    o.rotation_euler = [r.choice([0, 0, 0.3, 1.5707963]) for _ in range(3)]
    o.scale = [r.choice([1, 1, 0.5, 3, -1]) for _ in range(3)]
    bpy.ops.object.transform_apply(location=True, rotation=True, scale=True)
    add_modifiers(o)
    bpy.context.view_layer.update()
    desc = f"case {case}: {o.data.name} mods {[m.type for m in o.modifiers]}"
    if DUMP is not None:
        if case < DUMP:
            continue
        dg = bpy.context.evaluated_depsgraph_get()
        with mcb.mesh.evaluated(o, True, dg) as me:
            co, tris, _ = mcb.mesh.read(me)
        path = os.path.join(os.getcwd(), f"e2e-{SEED}-{case}.obj")
        with open(path, "w") as f:
            f.write("".join("v %r %r %r\n" % tuple(v) for v in co.tolist()))
            f.write("".join("f %d %d %d\n" % (a + 1, b + 1, c + 1) for a, b, c in tris.tolist()))
        print("dumped", path, desc, flush=True)
        break
    t0 = time.time()
    print("start", desc, flush=True)
    try:
        res = mcb.check_object(o, use_modifiers=True, verify=True)
    except ValueError as e:
        stats["unreadable"] = stats.get("unreadable", 0) + 1
        continue
    if res["proved"] is None:  # the proved checker ran out of time: nothing to compare
        stats["out of time"] = stats.get("out of time", 0) + 1
        print(f"out of time ({time.time() - t0:.0f} s, {res['faces']} faces):", desc, flush=True)
        continue
    if not res["proved"]["agrees"]:
        bad += 1
        print("DISAGREE (Lean vs Rust in the extension)", desc, flush=True)
        continue
    code, out = stl_check(o)
    if code is None:
        stats["out of time"] = stats.get("out of time", 0) + 1
        continue
    a = summary_of(res)
    if code == 2:
        if res["faces"] == 0:
            stats["no faces"] = stats.get("no faces", 0) + 1
            continue
        bad += 1
        print("STL unreadable", desc, out[:200], flush=True)
        continue
    b = summary_of(out)
    stats["OK" if a["ok"] else "NG"] = stats.get("OK" if a["ok"] else "NG", 0) + 1
    if coincident(o):
        dup += 1
        continue
    compared += 1
    if a != b:
        bad += 1
        print("MISMATCH", desc, "extension", a, "STL", b, flush=True)
    if time.time() - t0 > 5:
        print(f"slow ({time.time() - t0:.0f} s, {res['faces']} faces):", desc, flush=True)
print(f"e2e: {N} cases, {compared} compared, {dup} with coincident vertices (not compared), "
      f"{stats}, {bad} problems")
