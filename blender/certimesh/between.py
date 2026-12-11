# SPDX-License-Identifier: GPL-3.0-or-later
"""Which mesh objects overlap, nest or touch."""

from fractions import Fraction

import bpy
import certimesh as cm
import numpy as np

from . import mesh as meshdata
from .checkers import MAX_PAIRS, proved_check


def _world_triangles(obj, use_modifiers, depsgraph):
    """World-space vertex coordinates (doubles), triangles, their polygons, and whether the
    modifiers were applied."""
    applied = use_modifiers and meshdata.has_modifiers(obj)
    with meshdata.evaluated(obj, applied, depsgraph) as mesh:
        co, tris, polys = meshdata.read(mesh)
    return meshdata.world(co, obj.matrix_world), tris, polys, applied


# Shewchuk's bound for the floating-point orient3d: beyond it the sign is right.
_O3D = (7.0 + 56.0 * 2.0 ** -53) * 2.0 ** -53


def _exact_orient(a, b, c, d):
    """The sign of det[a - d, b - d, c - d], in exact rational arithmetic."""
    a, b, c, d = ([Fraction(x) for x in p] for p in (a, b, c, d))
    u = [a[k] - d[k] for k in range(3)]
    v = [b[k] - d[k] for k in range(3)]
    w = [c[k] - d[k] for k in range(3)]
    det = (u[0] * (v[1] * w[2] - v[2] * w[1]) - u[1] * (v[0] * w[2] - v[2] * w[0])
           + u[2] * (v[0] * w[1] - v[1] * w[0]))
    return (det > 0) - (det < 0)


def _orient(a, b, c, d):
    """Exact signs of det[a - d, b - d, c - d] for rows of k×3 arrays of doubles (or one row
    broadcast): +1 / -1 on either side of the plane abc, 0 on it."""
    a, b, c, d = np.broadcast_arrays(*(np.asarray(x, dtype=np.float64) for x in (a, b, c, d)))
    u, v, w = a - d, b - d, c - d
    det = (u[:, 0] * (v[:, 1] * w[:, 2] - v[:, 2] * w[:, 1])
           - u[:, 1] * (v[:, 0] * w[:, 2] - v[:, 2] * w[:, 0])
           + u[:, 2] * (v[:, 0] * w[:, 1] - v[:, 1] * w[:, 0]))
    perm = (np.abs(u[:, 0]) * (np.abs(v[:, 1] * w[:, 2]) + np.abs(v[:, 2] * w[:, 1]))
            + np.abs(u[:, 1]) * (np.abs(v[:, 0] * w[:, 2]) + np.abs(v[:, 2] * w[:, 0]))
            + np.abs(u[:, 2]) * (np.abs(v[:, 0] * w[:, 1]) + np.abs(v[:, 1] * w[:, 0])))
    sign = np.sign(det).astype(np.int64)
    for k in np.nonzero(np.abs(det) <= _O3D * perm)[0]:
        sign[k] = _exact_orient(a[k], b[k], c[k], d[k])
    return sign


def _orient2(a, b, c):
    """Exact sign of the 2D orientation of three points (pairs of doubles)."""
    a, b, c = ([Fraction(x) for x in p] for p in (a, b, c))
    det = (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
    return (det > 0) - (det < 0)


def _coplanar_overlap(P, Q):
    """For two triangles in one plane: +1 if they overlap with some area and face the same way
    (the solids behind them overlap), -1 if they overlap facing opposite ways (face-to-face
    contact), 0 if they only touch along a line or at a point."""
    n = np.cross(P[1] - P[0], P[2] - P[0])
    ax = int(np.argmax(np.abs(n)))
    keep = [k for k in range(3) if k != ax]
    p2, q2 = P[:, keep], Q[:, keep]
    op, oq = _orient2(*p2), _orient2(*q2)
    for tri, o, other in ((p2, op, q2), (q2, oq, p2)):
        for e in range(3):
            a, b = tri[e], tri[(e + 1) % 3]
            if all(_orient2(a, b, x) * o <= 0 for x in other):
                return 0  # an edge line separates them (they may touch on it)
    return 1 if op == oq else -1  # the projection keeps or flips both windings alike


def _surfaces_cross(P, Q):
    """How two meeting surfaces meet at the pairs (P[k], Q[k]) of their triangles (k×3×3):
    "strict" if at some pair each triangle has corners strictly on both sides of the other's
    plane, else "flush" if at some pair the two lie in one plane, overlap with some area and
    face the same way, else None."""
    k = len(P)
    sp = _orient(np.repeat(Q[:, 0], 3, 0), np.repeat(Q[:, 1], 3, 0), np.repeat(Q[:, 2], 3, 0),
                 P.reshape(-1, 3)).reshape(k, 3)
    sq = _orient(np.repeat(P[:, 0], 3, 0), np.repeat(P[:, 1], 3, 0), np.repeat(P[:, 2], 3, 0),
                 Q.reshape(-1, 3)).reshape(k, 3)
    straddles = lambda s: (s.min(axis=1) < 0) & (s.max(axis=1) > 0)
    if np.any(straddles(sp) & straddles(sq)):
        return "strict"
    if any(_coplanar_overlap(P[i], Q[i]) > 0 for i in np.nonzero(np.all(sp == 0, axis=1))[0]):
        return "flush"
    return None


def _closed(tris):
    """Every edge is on exactly two triangles (a closed surface: inside and outside make sense)."""
    if not len(tris):
        return False
    e = np.sort(np.concatenate([tris[:, [0, 1]], tris[:, [1, 2]], tris[:, [2, 0]]]), axis=1)
    _, counts = np.unique(e, axis=0, return_counts=True)
    return bool(np.all(counts == 2))


class _Surface:
    """A closed surface ready for inside / outside questions: its triangles' corners and boxes."""

    def __init__(self, V, T):
        self.A, self.B, self.C = V[T[:, 0]], V[T[:, 1]], V[T[:, 2]]
        self.lo = np.minimum(np.minimum(self.A, self.B), self.C)
        self.hi = np.maximum(np.maximum(self.A, self.B), self.C)
        self.reach = 4.0 * (float(np.max(np.abs(V))) + 1.0)  # beyond the surface's box


# Directions for the rays of `_inside` after +x: far from the axes and from each other.
_RAYS = [(1.0, 0.3183098861837907, 0.15915494309189535), (-0.4142135623730951, 1.0, 0.2360679774997897),
         (0.1415926535897931, -0.7320508075688772, 1.0), (-1.0, -0.6180339887498949, 0.5772156649015329)]


def _inside(p, S):
    """Whether point p is inside the closed surface S: True, False, or None when every ray
    tried meets an edge, a corner or the plane of a face that p or the ray end lies in (for
    example p on the surface). Exact: a segment from p to past the surface's box crosses the
    surface an odd number of times exactly when p is inside. The first ray goes along +x,
    where a box test leaves only the triangles in its way."""
    reach = S.reach + float(np.max(np.abs(p)))
    for d in [(1.0, 0.0, 0.0)] + _RAYS:
        q = p + reach * np.array(d)
        if d[1] == 0.0 and d[2] == 0.0:
            cand = ((S.lo[:, 1] <= p[1]) & (S.hi[:, 1] >= p[1]) & (S.lo[:, 2] <= p[2])
                    & (S.hi[:, 2] >= p[2]) & (S.hi[:, 0] >= p[0]))
        else:
            cand = np.all(S.hi >= np.minimum(p, q), axis=1) & np.all(S.lo <= np.maximum(p, q), axis=1)
        A, B, C = S.A[cand], S.B[cand], S.C[cand]
        if not len(A):
            return False
        sp, sq = _orient(A, B, C, p), _orient(A, B, C, q)
        reach_plane = sp * sq <= 0  # the segment pq reaches the plane
        a, b, c = A[reach_plane], B[reach_plane], C[reach_plane]
        if not len(a):
            return False
        s1, s2, s3 = _orient(p, q, a, b), _orient(p, q, b, c), _orient(p, q, c, a)
        line_in = ((s1 >= 0) & (s2 >= 0) & (s3 >= 0)) | ((s1 <= 0) & (s2 <= 0) & (s3 <= 0))
        touches = ((sp[reach_plane] == 0) | (sq[reach_plane] == 0)
                   | (s1 == 0) | (s2 == 0) | (s3 == 0))
        if np.any(line_in & touches):
            continue  # a degenerate hit: try another ray
        return bool(np.count_nonzero(line_in) % 2)
    return None


# How many corners of a would-be inner object `_contains` looks at, at most.
_CORNERS = 64


def _contains(S, Vi, Ti):
    """Whether the closed surface S holds the other surface: none of the corners of (Vi, Ti)
    looked at (all, or `_CORNERS` spread over them) is strictly outside, and one is strictly
    inside (corners on the surface do not tell)."""
    used = np.unique(Ti)
    inside = False
    for v in used[:: max(1, -(-len(used) // _CORNERS))]:
        r = _inside(Vi[v], S)
        if r is False:
            return False
        inside = inside or r is True
    return inside


def between_objects(objects, use_modifiers=True, depsgraph=None, verify=True):
    """Which mesh objects overlap, nest or touch, in world coordinates.

    All the objects' triangles are put in one mesh and its self-intersections are checked
    (check 6: two triangles that share a point, other than through shared vertex numbers;
    triangles of different objects share none, so touching counts). Only triangles whose box
    meets another object's box take part. Returns {"pairs": {(i, j): [(t, u), ...]}} with
    object indices i < j into `objects` and their triangle numbers ("truncated": True when more
    than `MAX_PAIRS` intersecting triangle pairs exist, and only the first were looked at, so
    some meeting objects may be missed); "relation": for each pair
    of objects that meet or nest, "cross" (their surfaces pass through each other: the solids
    overlap), "inside" (one closed object holds the other, whose surface may touch it from
    inside or not meet it at all; "outer" names the holder) or "touch" (the surfaces meet
    without crossing), all decided with exact signs; "bbox" and "around": a box around where
    they meet (or around the inner object) and its centre; per object,
    "polygons": the polygon of each triangle and "applied": whether its modifiers were
    applied; and "proved": None, or {"agrees": ...} when the proved checker ran (its pairs are
    the ones returned). Raises ValueError if the triangles cannot be checked (e.g. a NaN)."""
    dg = depsgraph or bpy.context.evaluated_depsgraph_get()
    parts = [_world_triangles(o, use_modifiers, dg) for o in objects]
    boxes = [(w[t.ravel()].min(axis=0), w[t.ravel()].max(axis=0)) if len(t) else None
             for w, t, _, _ in parts]
    verts, tris, owner = _near_triangles(parts, boxes)

    def cross(pairs):
        out = {}
        for a, b in pairs:
            (i, t), (j, u) = owner[a], owner[b]
            if i != j:
                key, val = ((i, j), (t, u)) if i < j else ((j, i), (u, t))
                out.setdefault(key, []).append(val)
        return {k: sorted(v) for k, v in sorted(out.items())}

    r = {"polygons": [p for _, _, p, _ in parts], "applied": [a for _, _, _, a in parts],
         "proved": None, "truncated": False}
    r["pairs"] = {}
    if len(tris):
        si = cm.check(verts, tris, base=0, max_pairs=MAX_PAIRS)["checks"]["self_intersection"]
        fast = si["pairs"]
        r["truncated"] = si["truncated"]
        r["pairs"] = cross(fast)
    r["proved_note"] = "not asked for"
    if verify and len(tris):
        lean, r["proved_note"] = proved_check(verts, tris)
        if lean is not None:
            proved = lean["checks"]["self_intersection"]["pairs"]
            r["proved"] = {"agrees": sorted(map(tuple, proved)) == sorted(map(tuple, fast))}
            r["pairs"] = cross(proved)
    r["around"], r["bbox"], r["relation"], r["outer"] = _relations(parts, boxes, r["pairs"])
    return r


def _near_triangles(parts, boxes):
    """One mesh of the objects' triangles whose boxes meet another object's box: its
    vertices, its triangles, and for each triangle (object index, triangle number)."""
    vparts, tparts, owner, nv = [], [], [], 0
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
        vparts.append(w)
        tparts.append(t[ks] + nv)
        nv += len(w)
        owner.extend((i, int(k)) for k in ks)
    verts = np.concatenate(vparts) if vparts else np.zeros((0, 3))
    tris = np.concatenate(tparts) if tparts else np.zeros((0, 3), dtype=np.int64)
    return verts, tris, owner


def _relations(parts, boxes, pairs):
    """For the objects' meeting triangle pairs `pairs`: "around", "bbox", "relation" and
    "outer" as `between_objects` gives them."""
    # where: two intersecting triangles meet inside both their boxes
    around, bbox, relation, outer_of = {}, {}, {}, {}
    meet = {}
    for (i, j), tu in pairs.items():
        (wa, ta, _, _), (wb, tb, _, _) = parts[i], parts[j]
        pa = wa[ta[[t for t, _ in tu]]]
        pb = wb[tb[[u for _, u in tu]]]
        lo = np.maximum(pa.min(axis=1), pb.min(axis=1))
        hi = np.minimum(pa.max(axis=1), pb.max(axis=1))
        lo, hi = lo.min(axis=0), hi.max(axis=0)
        bbox[(i, j)] = (tuple(map(float, lo)), tuple(map(float, hi)))
        around[(i, j)] = tuple(float(x) for x in (lo + hi) / 2)
        meet[(i, j)] = _surfaces_cross(pa, pb)
        relation[(i, j)] = "cross" if meet[(i, j)] == "strict" else "touch"
    # one closed object inside another: their surfaces touch without crossing, or do not meet
    closed = [_closed(t) for _, t, _, _ in parts]
    surface = {}
    within = lambda a, b: bool(np.all(a[0] >= b[0]) and np.all(a[1] <= b[1]))
    for i in range(len(parts)):
        for j in range(i + 1, len(parts)):
            if boxes[i] is None or boxes[j] is None or relation.get((i, j)) == "cross":
                continue
            for inner, outer in ((i, j), (j, i)):
                if not (closed[outer] and within(boxes[inner], boxes[outer])):
                    continue
                (wi, ti, _, _), (wo, to, _, _) = parts[inner], parts[outer]
                if outer not in surface:
                    surface[outer] = _Surface(wo, to)
                if _contains(surface[outer], wi, ti):
                    relation[(i, j)], outer_of[(i, j)] = "inside", outer
                    if (i, j) not in pairs:
                        lo, hi = boxes[inner]
                        bbox[(i, j)] = (tuple(map(float, lo)), tuple(map(float, hi)))
                        around[(i, j)] = tuple(float(x) for x in (lo + hi) / 2)
                    break
            if meet.get((i, j)) == "flush" and relation[(i, j)] == "touch":
                relation[(i, j)] = "cross"  # faces flush and facing alike: the solids overlap
    return around, bbox, dict(sorted(relation.items())), outer_of
