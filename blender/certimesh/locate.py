# SPDX-License-Identifier: GPL-3.0-or-later
"""Selecting what a check found, and turning the 3D views to it."""

import bpy

from .checkers import KINDS


def select(obj, r, kind):
    """Select the elements of `kind` (only those) and enter Edit Mode. Returns their count."""
    return _select(obj, KINDS[kind][1], r["select"][kind])


def problem_elements(r, p):
    """The Blender elements of one summary problem, as (element type, indices), or None when
    they cannot be named (modifiers applied, or the problem names no elements)."""
    if r.get("modifiers_applied"):
        return None
    if p["kind"] == "non_manifold_edges":
        return "EDGE", list(r["select"]["non_manifold"])
    if "faces" in p:
        polys = r["triangle_polygons"]
        return "FACE", sorted({polys[k - 1] for k in p["faces"]})
    if "vertices" in p:
        return "VERT", [v - 1 for v in p["vertices"]]
    return None


def problem_label(p):
    """A short name for a summary problem, for a list."""
    m = p["message"]
    head = m.split(": ")[0]
    return head if len(head) <= 48 else m[:45] + "…"


def show_problem(context, obj, r, i):
    """Select problem `i` of the summary (Edit Mode) when its elements can be named, and turn
    every 3D view to it. Returns the number of elements selected."""
    p = r["summary"]["problems"][i]
    el = problem_elements(r, p)
    n = _select(obj, *el) if el else 0
    box = p.get("bbox")
    if box is None and p.get("where") is not None:
        box = [p["where"], p["where"]]
    if box is not None and context.screen is not None:
        lo, hi = box
        centre = [(a + b) / 2 for a, b in zip(lo, hi)]
        size = max(max(b - a for a, b in zip(lo, hi)), 1e-3 * max(1.0, *map(abs, centre)))
        for area in context.screen.areas:
            if area.type == "VIEW_3D":
                rv3d = area.spaces.active.region_3d
                rv3d.view_location = centre
                rv3d.view_distance = 2.5 * size
                area.tag_redraw()
    return n


def _select(obj, elem, ids):
    mesh = obj.data
    if obj.mode == "EDIT":
        bpy.ops.object.mode_set(mode="OBJECT")
    for seq in (mesh.vertices, mesh.edges, mesh.polygons):
        seq.foreach_set("select", [False] * len(seq))
    seq = {"FACE": mesh.polygons, "EDGE": mesh.edges, "VERT": mesh.vertices}[elem]
    for i in ids:
        if i < len(seq):
            seq[i].select = True
            if elem != "VERT":  # Edit Mode shows what its vertices say
                for v in seq[i].vertices:
                    mesh.vertices[v].select = True
    if bpy.context.view_layer.objects.active == obj:
        bpy.ops.object.mode_set(mode="EDIT")
        bpy.context.tool_settings.mesh_select_mode = (elem == "VERT", elem == "EDGE", elem == "FACE")
    return len(ids)
