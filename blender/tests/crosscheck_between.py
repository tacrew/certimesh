# SPDX-License-Identifier: GPL-3.0-or-later
"""Cross-check `between_objects` against Blender's own (floating-point) geometry: random
closed primitives placed at random, where touching has probability zero, so

- surfaces meet (BVHTree.overlap finds triangle pairs)  -> "cross",
- they do not, but a corner of one is inside the other  -> "inside" (ray parity with ray_cast),
- otherwise                                             -> no relation.

Pairs the float oracle cannot settle (a corner within 1e-6 of the other surface) are skipped.
Run: blender -b --python blender/tests/crosscheck_between.py -- [N] [SEED]
"""
import random
import sys

import bpy
from mathutils import Euler, Vector
from mathutils.bvhtree import BVHTree

cmb = None
for name in ("bl_ext.user_default.certimesh", "certimesh"):
    try:
        cmb = __import__(name, fromlist=["between_objects"])
        if hasattr(cmb, "between_objects"):
            break
    except ImportError:
        pass

args = sys.argv[sys.argv.index("--") + 1:] if "--" in sys.argv else []
N = int(args[0]) if args else 200
r = random.Random(int(args[1]) if len(args) > 1 else 1)

ADD = [
    lambda: bpy.ops.mesh.primitive_cube_add(size=1),
    lambda: bpy.ops.mesh.primitive_ico_sphere_add(subdivisions=2, radius=0.6),
    lambda: bpy.ops.mesh.primitive_uv_sphere_add(segments=16, ring_count=8, radius=0.5),
    lambda: bpy.ops.mesh.primitive_cylinder_add(vertices=12, radius=0.4, depth=1.2),
    lambda: bpy.ops.mesh.primitive_cone_add(vertices=10, radius1=0.5, depth=1),
    lambda: bpy.ops.mesh.primitive_torus_add(major_radius=0.6, minor_radius=0.15,
                                             major_segments=16, minor_segments=8),
]


def world_bvh(o):
    m = o.matrix_world
    me = o.data
    me.calc_loop_triangles()
    vs = [m @ v.co for v in me.vertices]
    return BVHTree.FromPolygons(vs, [t.vertices[:] for t in me.loop_triangles]), vs


def inside(bvh, p):
    """Ray parity along a slanted direction; None when a hit is too close to call."""
    d = Vector((1.0, 0.3183, 0.1591)).normalized()
    n, q, seen = 0, p.copy(), set()
    if bvh.find_nearest(p)[3] < 1e-6:
        return None
    for _ in range(1000):
        hit, _, idx, dist = bvh.ray_cast(q, d)
        if hit is None:
            return n % 2 == 1
        if idx not in seen:  # ray_cast can return the triangle just left again
            seen.add(idx)
            n += 1
        q = hit + d * 1e-6
    return None


bad = skipped = done = 0
counts = {}
for case in range(N):
    for o in list(bpy.data.objects):
        bpy.data.objects.remove(o)
    objs = []
    for k in range(2):
        r.choice(ADD)()
        o = bpy.context.active_object
        o.name = f"P{k}"
        s = r.choice([0.3, 0.6, 1.0, 1.5, 2.5])
        o.scale = (s * r.uniform(0.7, 1.3), s * r.uniform(0.7, 1.3), s * r.uniform(0.7, 1.3))
        o.rotation_euler = Euler([r.uniform(0, 6.3) for _ in range(3)])
        o.location = [r.uniform(-1.2, 1.2) for _ in range(3)]
        objs.append(o)
    bpy.context.view_layer.update()
    (ba, va), (bb, vb) = world_bvh(objs[0]), world_bvh(objs[1])
    meet = bool(ba.overlap(bb))
    if meet:
        want = "cross"
    else:
        a_in_b = [inside(bb, p) for p in va[:: max(1, len(va) // 16)]]
        b_in_a = [inside(ba, p) for p in vb[:: max(1, len(vb) // 16)]]
        if None in a_in_b + b_in_a:
            skipped += 1
            continue
        want = "inside" if any(a_in_b) or any(b_in_a) else None
    got = cmb.between_objects(objs, verify=(case % 10 == 0))
    rel = got["relation"].get((0, 1))
    done += 1
    counts[want] = counts.get(want, 0) + 1
    if rel != want or (got["proved"] is not None and not got["proved"]["agrees"]):
        bad += 1
        if not meet:
            print("  oracle a_in_b", a_in_b, "b_in_a", b_in_a, "va0", tuple(va[0]), "loc", tuple(objs[0].matrix_world.translation))
        print("MISMATCH", case, "want", want, "got", rel, got["proved"],
              [(o.data.name, tuple(o.location), tuple(o.rotation_euler), tuple(o.scale)) for o in objs])
print(f"crosscheck: {done} cases {counts}, {skipped} skipped, {bad} mismatches")
