"""Which mesh objects touch or overlap each other."""

import bpy
import meshcheck as mc
import numpy as np

from . import mesh as meshdata
from .checkers import lean_check


def _world_triangles(obj, use_modifiers, depsgraph):
    """World-space vertex coordinates (doubles), triangles, their polygons, and whether the
    modifiers were applied."""
    applied = use_modifiers and meshdata.has_modifiers(obj)
    with meshdata.evaluated(obj, applied, depsgraph) as mesh:
        co, tris, polys = meshdata.read(mesh)
    return meshdata.world(co, obj.matrix_world), tris, polys, applied


def between_objects(objects, use_modifiers=True, depsgraph=None, verify=True):
    """Which mesh objects touch or overlap each other, in world coordinates.

    All the objects' triangles are put in one mesh and its self-intersections are checked
    (check 6: two triangles that share a point, other than through shared vertex numbers;
    triangles of different objects share none, so touching counts). Only triangles whose box
    meets another object's box take part. Returns {"pairs": {(i, j): [(t, u), ...]}} with
    object indices i < j into `objects` and their triangle numbers, "bbox" and "around": per
    pair, a box around where they meet and its centre, "polygons": per object, the polygon of each triangle,
    "applied": per object, whether its modifiers were applied, and "proved": None, or {"agrees": ...} when the proved checker ran (its pairs are the ones
    returned). Raises ValueError if the triangles cannot be checked (e.g. a NaN)."""
    dg = depsgraph or bpy.context.evaluated_depsgraph_get()
    parts = [_world_triangles(o, use_modifiers, dg) for o in objects]
    boxes = [(w[t.ravel()].min(axis=0), w[t.ravel()].max(axis=0)) if len(t) else None
             for w, t, _, _ in parts]
    verts, tris, owner = [], [], []
    for i, (w, t, _, _) in enumerate(parts):
        if not len(t):
            continue
        lo, hi = w[t].min(axis=1), w[t].max(axis=1)
        keep = np.zeros(len(t), dtype=bool)
        for j, b in enumerate(boxes):
            if j != i and b is not None:
                keep |= np.all(lo <= b[1], axis=1) & np.all(hi >= b[0], axis=1)
        ks = np.nonzero(keep)[0]
        if not len(ks):
            continue
        base = len(verts)
        verts.extend(map(tuple, w.tolist()))
        tris.extend(map(tuple, (t[ks] + base).tolist()))
        owner.extend((i, int(k)) for k in ks)

    def cross(pairs):
        out = {}
        for a, b in pairs:
            (i, t), (j, u) = owner[a], owner[b]
            if i != j:
                key, val = ((i, j), (t, u)) if i < j else ((j, i), (u, t))
                out.setdefault(key, []).append(val)
        return {k: sorted(v) for k, v in sorted(out.items())}

    r = {"polygons": [p for _, _, p, _ in parts], "applied": [a for _, _, _, a in parts],
         "proved": None}
    if not tris:
        r["pairs"] = {}
        return r
    fast = mc.check(verts, tris, base=0)["checks"]["self_intersection"]["pairs"]
    r["pairs"] = cross(fast)
    if verify:
        lean = lean_check(verts, tris)
        if lean is not None:
            proved = lean["checks"]["self_intersection"]["pairs"]
            r["proved"] = {"agrees": sorted(map(tuple, proved)) == sorted(map(tuple, fast))}
            r["pairs"] = cross(proved)
    # where: two intersecting triangles meet inside both their boxes
    r["around"], r["bbox"] = {}, {}
    for (i, j), tu in r["pairs"].items():
        (wa, ta, _, _), (wb, tb, _, _) = parts[i], parts[j]
        pa = wa[ta[[t for t, _ in tu]]]
        pb = wb[tb[[u for _, u in tu]]]
        lo = np.maximum(pa.min(axis=1), pb.min(axis=1))
        hi = np.minimum(pa.max(axis=1), pb.max(axis=1))
        lo, hi = lo.min(axis=0), hi.max(axis=0)
        r["bbox"][(i, j)] = (tuple(map(float, lo)), tuple(map(float, hi)))
        r["around"][(i, j)] = tuple(float(x) for x in (lo + hi) / 2)
    return r
