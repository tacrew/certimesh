"""Blender mesh ⇄ meshcheck, with no UI. Triangle numbers map back to polygons."""

import bpy
import meshcheck as mc

# kind, label, element type
KINDS = {
    "indices": ("Bad vertex numbers", "FACE"),
    "degenerate": ("Degenerate faces", "FACE"),
    "boundary": ("Boundary edges", "EDGE"),
    "non_manifold": ("Non-manifold edges", "EDGE"),
    "orientation": ("Flipped edges", "EDGE"),
    "self_intersection": ("Self-intersecting faces", "FACE"),
    "pinched": ("Pinched vertices", "VERT"),
    "outward": ("Inside out / no volume", "FACE"),
    "isolated": ("Isolated vertices", "VERT"),
}


def mesh_arrays(mesh):
    """Vertex coordinates (exact float32 values) and triangles with their polygon indices."""
    mesh.calc_loop_triangles()
    verts = [tuple(v.co) for v in mesh.vertices]
    tris = [tuple(t.vertices) for t in mesh.loop_triangles]
    polys = [t.polygon_index for t in mesh.loop_triangles]
    return verts, tris, polys


def check_object(obj, use_modifiers=False, depsgraph=None):
    """Check a mesh object. Returns the `meshcheck --json` dict (0-based; face numbers are
    triangle numbers) plus "polygons": for each check, the Blender polygon / edge / vertex
    indices to select. Raises ValueError if the mesh cannot be checked (e.g. a NaN)."""
    if obj.type != "MESH":
        raise ValueError(f"{obj.name} is not a mesh")
    if use_modifiers:
        dg = depsgraph or bpy.context.evaluated_depsgraph_get()
        ev = obj.evaluated_get(dg)
        mesh = ev.to_mesh()
        try:
            r = _check_mesh(mesh)
        finally:
            ev.to_mesh_clear()
        r["modifiers_applied"] = True  # element indices refer to the evaluated mesh
        return r
    return _check_mesh(obj.data)


def _check_mesh(mesh):
    verts, tris, polys = mesh_arrays(mesh)
    r = mc.check(verts, tris, base=0)
    c = r["checks"]
    face = lambda ks: sorted({polys[k] for k in ks})
    edge_of = {tuple(sorted(e.vertices)): e.index for e in mesh.edges}
    edges = lambda es: sorted({edge_of[t] for t in (tuple(sorted(x["edge"])) for x in es) if t in edge_of})
    r["select"] = {
        "indices": face(c["indices"]["out_of_range_faces"] + c["indices"]["repeated_index_faces"]),
        "degenerate": face(c["degenerate"]["faces"]),
        "boundary": edges(c["edges"]["boundary"]),
        "non_manifold": edges(c["edges"]["non_manifold"]),
        "orientation": edges(c["orientation"]["edges"]),
        "self_intersection": face([k for d in c["self_intersection"]["pairs"] for k in d]),
        "pinched": list(c["pinched_vertices"]["vertices"]),
        # the whole closed mesh points inward (or encloses nothing); open meshes are left out
        "outward": list(range(len(mesh.polygons)))
        if c["watertight"]["ok"] and not c["outward"]["ok"] else [],
        "isolated": list(r["warnings"]["isolated_vertices"]),
    }
    return r


def rows(r):
    return [(k, KINDS[k][0], len(r["select"][k])) for k in KINDS]


def summary(r):
    if r["ok"]:
        return "OK: closed, outward, no self-intersections"
    bad = [label.lower() for k, label, n in rows(r) if n and k != "isolated"]
    if not bad and r["faces"] == 0:
        bad = ["no faces"]
    elif not bad and not r["checks"]["outward"]["ok"]:
        bad = ["encloses no volume"]
    return "NG: " + ", ".join(bad) if bad else "NG"


def select(obj, r, kind):
    """Select the elements of `kind` (only those) and enter Edit Mode. Returns their count."""
    mesh = obj.data
    if obj.mode == "EDIT":
        bpy.ops.object.mode_set(mode="OBJECT")
    for seq in (mesh.vertices, mesh.edges, mesh.polygons):
        seq.foreach_set("select", [False] * len(seq))
    ids = r["select"][kind]
    elem = KINDS[kind][1]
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
