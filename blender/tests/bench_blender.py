# SPDX-License-Identifier: GPL-3.0-or-later
"""Where the time goes when a Blender user checks a mesh, and how Blender's own way of finding
intersecting faces compares (the 3D-Print Toolbox's: a BVH tree of the mesh overlapped with
itself, in floating point).

Run: blender -b --python blender/tests/bench_blender.py -- FILE.stl|FILE.obj ... > out.jsonl
Each line, seconds: "read" (the mesh out of Blender), "fast" (the fast checker, all eight
checks and the summary), "write" (the mesh as binary PLY for the proved checker), "proved" (the proved checker
itself), "all" (Check Mesh as the button runs it), "bvh" (the toolbox's overlap), with
"bvh_faces" and "faces_hit" (faces it and certimesh find in intersecting pairs) and
"blender_mb" / "proved_mb" (peak memory of Blender and of the proved checker's process).
"""
import json
import os
import resource
import subprocess
import sys
import tempfile
import time

import bmesh
import bpy
from mathutils.bvhtree import BVHTree

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "scripts"))
from realdata import read_obj, read_stl  # noqa: E402

cmb = __import__("bl_ext.user_default.certimesh", fromlist=["checkers", "mesh"])
ck, md = cmb.checkers, cmb.mesh

for path in sys.argv[sys.argv.index("--") + 1:]:
    V, F = (read_stl if path.lower().endswith(".stl") else read_obj)(path)
    me = bpy.data.meshes.new("m")
    me.from_pydata(V.tolist(), [], F.tolist())
    me.update()
    o = bpy.data.objects.new("m", me)
    bpy.context.scene.collection.objects.link(o)
    rec = {"file": os.path.basename(path), "faces": len(F)}
    tm = lambda: time.perf_counter()  # noqa: E731

    t = tm()
    co, tris, _ = md.read(me)
    w = md.world(co, o.matrix_world)
    rec["read"] = round(tm() - t, 3)

    t = tm()
    import certimesh as cm
    # as Check Mesh calls it: the arrays as they are, with the summary
    r = cm.check(co, tris, base=0, summary=True, summary_numbers=False, summary_vertices=w,
                 max_pairs=ck.MAX_PAIRS)
    rec["fast"] = round(tm() - t, 3)
    fast_faces = {k for p in r["checks"]["self_intersection"]["pairs"] for k in p}

    with tempfile.TemporaryDirectory() as d:
        t = tm()
        # as Check Mesh writes it: the stored coordinates
        ply = os.path.join(d, "m.ply")
        ck.write_ply(ply, co, tris)
        rec["write"] = round(tm() - t, 3)
        t = tm()
        p = subprocess.run(["/usr/bin/time", "-f", "MAXRSS %M", ck.lean_path(), "--json",
                            "--max-pairs", str(ck.MAX_PAIRS), ply], capture_output=True, text=True)
        rec["proved"] = round(tm() - t, 3)
        rec["proved_mb"] = round(int(p.stderr.split("MAXRSS ")[-1].split()[0]) / 1024, 1)

    t = tm()
    ck.check_object(o, verify=True)
    rec["all"] = round(tm() - t, 3)

    t = tm()
    bm = bmesh.new()
    bm.from_mesh(me)
    tree = BVHTree.FromBMesh(bm, epsilon=0.00001)
    overlap = tree.overlap(tree)
    rec["bvh"] = round(tm() - t, 3)
    bm.free()
    rec["bvh_faces"] = len({i for pair in overlap for i in pair})
    rec["faces_hit"] = len(fast_faces)
    rec["blender_mb"] = round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024, 1)
    print(json.dumps(rec), flush=True)
    bpy.data.objects.remove(o)
    bpy.data.meshes.remove(me)
