"""Time Blender's own way of finding intersecting faces (as the 3D-Print Toolbox does: a BVH
tree of the mesh overlapped with itself, in floating point) against the meshcheck extension's
fast checker, on the same meshes, inside Blender.

Run: blender -b --python blender/tests/bench_bvh.py -- FILE.stl|FILE.obj ... > out.jsonl
Each line: {"file", "faces", "bvh_s", "bvh_faces", "mc_s", "mc_pairs", "mc_faces"}; the meshcheck time
covers all eight checks (the mesh read through the extension, as when checking an object).
"""
import json
import os
import sys
import time

import bmesh
import bpy
from mathutils.bvhtree import BVHTree

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "scripts"))
from realdata import read_obj, read_stl  # noqa: E402

mcb = __import__("bl_ext.user_default.meshcheck", fromlist=["checkers"])

for path in sys.argv[sys.argv.index("--") + 1:]:
    V, F = (read_stl if path.lower().endswith(".stl") else read_obj)(path)
    me = bpy.data.meshes.new("m")
    me.from_pydata(V.tolist(), [], F.tolist())
    me.update()
    o = bpy.data.objects.new("m", me)
    bpy.context.scene.collection.objects.link(o)
    # the toolbox: bmesh, BVH tree, overlap with itself, minus pairs sharing a vertex
    t = time.perf_counter()
    bm = bmesh.new()
    bm.from_mesh(me)
    tree = BVHTree.FromBMesh(bm, epsilon=0.00001)
    overlap = tree.overlap(tree)
    faces = {i for pair in overlap for i in pair}
    bvh_s = time.perf_counter() - t
    bm.free()
    t = time.perf_counter()
    r = mcb.check_object(o, verify=False)
    mc_s = time.perf_counter() - t
    print(json.dumps({"file": os.path.basename(path), "faces": len(F), "bvh_s": round(bvh_s, 3),
                      "bvh_faces": len(faces), "mc_s": round(mc_s, 3),
                      "mc_pairs": len(r["checks"]["self_intersection"]["pairs"]),
                      "mc_faces": len({k for d in r["checks"]["self_intersection"]["pairs"] for k in d})}),
          flush=True)
    bpy.data.objects.remove(o)
    bpy.data.meshes.remove(me)
