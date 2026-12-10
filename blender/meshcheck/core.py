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
            r = _check_mesh(mesh, obj.matrix_world)
        finally:
            ev.to_mesh_clear()
        r["modifiers_applied"] = True  # element indices refer to the evaluated mesh
        return r
    return _check_mesh(obj.data, obj.matrix_world)


def _check_mesh(mesh, matrix=None):
    verts, tris, polys = mesh_arrays(mesh)
    world = [tuple(matrix @ v.co) for v in mesh.vertices] if matrix is not None else None
    # the checks use the stored coordinates; the summary speaks in world coordinates
    r = mc.check(verts, tris, base=0, summary=True, summary_numbers=False, summary_vertices=world)
    r["triangle_polygons"] = polys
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


# --- feedback for language models (and people) ---

LIST = 30


def _ids(xs):
    xs = sorted(set(xs))
    shown = ", ".join(str(x) for x in xs[:LIST])
    return shown + (f", … ({len(xs)} in all)" if len(xs) > LIST else "")


def _blender_refs(r, p):
    """Blender element indices for one summary problem (0-based)."""
    polys = r["triangle_polygons"]
    kind = p["kind"]
    if kind == "non_manifold_edges":
        return f"Blender edges {_ids(r['select']['non_manifold'])}"
    if "faces" in p:
        return f"Blender polygons {_ids(polys[k - 1] for k in p['faces'])}"
    if "vertices" in p:
        return f"Blender vertices {_ids(v - 1 for v in p['vertices'])}"
    return ""


def _has_modifiers(obj):
    return any(m.show_viewport for m in obj.modifiers)


def feedback(obj=None, use_modifiers=True, depsgraph=None):
    """What is wrong with a mesh object, as text for a language model or a person.

    Checks the object as it would be exported (modifiers applied, unless use_modifiers=False)
    and says, for each problem, what it is and where it is in world coordinates. When the
    indices are those of the object's own mesh (no modifiers, or use_modifiers=False) it also
    names the Blender vertices / edges / polygons involved (0-based, as in bmesh and
    mesh.vertices). The checks are exact; nothing in the scene is changed.
    """
    obj = obj or bpy.context.active_object
    if obj is None:
        return "meshcheck: no object given and no active object"
    if obj.type != "MESH":
        return f"meshcheck: {obj.name!r} is a {obj.type.lower()}, not a mesh"
    applied = use_modifiers and _has_modifiers(obj)
    try:
        r = check_object(obj, use_modifiers=applied, depsgraph=depsgraph)
    except ValueError as e:
        return f'Object "{obj.name}": cannot be checked: {e}'
    s = r["summary"]
    m = s["mesh"]
    how = "modifiers applied, " if applied else ""
    out = [f'Object "{obj.name}" ({how}world coordinates): {s["message"]}']
    line = f"  mesh: {m['vertices']} vertices, {m['faces']} triangles, {m['shells']} shell" + ("" if m["shells"] == 1 else "s")
    if m["bbox"]:
        line += f", bounding box {tuple(m['bbox'][0])} to {tuple(m['bbox'][1])}"
    out.append(line + (f", volume {m['volume']}" if m["volume"] is not None
                       else ", volume undefined (not closed)"))
    for p in s["problems"]:
        refs = "" if applied else _blender_refs(r, p)
        out.append(f"  - [check {p['check']}] {p['message']}" + (f" [{refs}]" if refs else ""))
    for w in s["warnings"]:
        refs = ""
        if w["kind"] == "isolated_vertices" and not applied:
            refs = f"Blender vertices {_ids(r['select']['isolated'])}"
        out.append(f"  - [warning] {w['message']}" + (f" [{refs}]" if refs else ""))
    if obj.matrix_world.determinant() < 0:
        out.append("  - [warning] the object has a negative scale: in world space its faces are "
                   "wound the other way (normals point inward) unless the scale is applied or "
                   "the exporter corrects it")
    return "\n".join(out)


def feedback_all(objects=None, use_modifiers=True):
    """`feedback` for several mesh objects (default: every visible mesh object in the scene)."""
    if objects is None:
        objects = [o for o in bpy.context.scene.objects if o.type == "MESH" and o.visible_get()]
    if not objects:
        return "meshcheck: no mesh objects"
    dg = bpy.context.evaluated_depsgraph_get()
    return "\n".join(feedback(o, use_modifiers, dg) for o in objects)
