# SPDX-License-Identifier: GPL-3.0-or-later
"""Blender meshes as arrays, as the checkers see them: the vertex coordinates Blender stores
(float32, so exact as doubles) and the triangles of `loop_triangles` with their polygons."""

from contextlib import contextmanager

import bpy
import numpy as np


def has_modifiers(obj):
    return any(m.show_viewport for m in obj.modifiers)


@contextmanager
def evaluated(obj, use_modifiers, depsgraph=None):
    """The object's mesh, with its modifiers applied when `use_modifiers` (then the indices
    are the evaluated mesh's, not the object's own)."""
    if not use_modifiers:
        yield obj.data
        return
    ev = obj.evaluated_get(depsgraph or bpy.context.evaluated_depsgraph_get())
    mesh = ev.to_mesh()
    try:
        yield mesh
    finally:
        ev.to_mesh_clear()


def read(mesh):
    """Vertex coordinates (n×3 doubles holding the stored float32 values), triangles (t×3)
    and the polygon of each triangle (t)."""
    mesh.calc_loop_triangles()
    co = np.empty(len(mesh.vertices) * 3, dtype=np.float32)
    mesh.vertices.foreach_get("co", co)
    tris = np.empty(len(mesh.loop_triangles) * 3, dtype=np.int64)
    mesh.loop_triangles.foreach_get("vertices", tris)
    polys = np.empty(len(mesh.loop_triangles), dtype=np.int64)
    mesh.loop_triangles.foreach_get("polygon_index", polys)
    return co.reshape(-1, 3).astype(np.float64), tris.reshape(-1, 3), polys


def world(co, matrix):
    """Coordinates moved to world space (doubles)."""
    m = np.array(matrix, dtype=np.float64)
    return co @ m[:3, :3].T + m[:3, 3]


def edge_indices(mesh, pairs):
    """The indices of the mesh's edges joining the given vertex pairs (pairs that are not
    edges of the mesh, such as the diagonals of a quad, are left out)."""
    if not pairs:
        return []
    ev = np.empty(len(mesh.edges) * 2, dtype=np.int64)
    mesh.edges.foreach_get("vertices", ev)
    ev = np.sort(ev.reshape(-1, 2), axis=1)
    n = max(len(mesh.vertices), 1)
    want = np.array(sorted({min(a, b) * n + max(a, b) for a, b in pairs}), dtype=np.int64)
    return sorted(int(i) for i in np.nonzero(np.isin(ev[:, 0] * n + ev[:, 1], want))[0])
