"""Blender mesh ⇄ meshcheck, with no UI. Triangle numbers map back to polygons.

Two checkers run on the same triangles: the fast one (Rust, the `meshcheck` wheel) and the
proved one (Lean, the bundled `bin/meshcheck-lean` program, whose results are proved to match
the definitions in its spec). The proved checker gives the verdict; the fast one gives the
summary and the locations, and must agree with it.
"""

import json
import os
import shutil
import subprocess
import sys
import tempfile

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


def check_object(obj, use_modifiers=False, depsgraph=None, verify=True):
    """Check a mesh object. Returns the `meshcheck --json` dict (0-based; face numbers are
    triangle numbers) plus "select": for each check, the Blender polygon / edge / vertex
    indices to select, and "proved": the proved checker's verdict ({"ok", "agrees"}, or None
    when `verify` is False or no proved checker is bundled). Raises ValueError if the mesh
    cannot be checked (e.g. a NaN)."""
    if obj.type != "MESH":
        raise ValueError(f"{obj.name} is not a mesh")
    if use_modifiers:
        dg = depsgraph or bpy.context.evaluated_depsgraph_get()
        ev = obj.evaluated_get(dg)
        mesh = ev.to_mesh()
        try:
            r = _check_mesh(mesh, obj.matrix_world, verify)
        finally:
            ev.to_mesh_clear()
        r["modifiers_applied"] = True  # element indices refer to the evaluated mesh
        return r
    return _check_mesh(obj.data, obj.matrix_world, verify)


# --- the proved checker ---

LEAN_NAME = "meshcheck-lean.exe" if sys.platform == "win32" else "meshcheck-lean"


def lean_path():
    """The bundled proved checker, ready to run, or None if this build has none."""
    src = os.path.join(os.path.dirname(__file__), "bin", LEAN_NAME)
    if not os.path.isfile(src):
        return None
    if sys.platform == "win32" or os.access(src, os.X_OK):
        return src
    # Installing from a zip drops the executable bit, and the extension's own folder may be
    # read-only: run a copy from the extension's user folder.
    d = bpy.utils.extension_path_user(__package__, path="bin", create=True)
    dst = os.path.join(d, LEAN_NAME)
    st = os.stat(src)
    if not (os.path.isfile(dst) and os.path.getsize(dst) == st.st_size
            and os.path.getmtime(dst) >= st.st_mtime and os.access(dst, os.X_OK)):
        tmp = dst + ".tmp"
        shutil.copyfile(src, tmp)
        os.chmod(tmp, 0o755)
        os.replace(tmp, dst)
    return dst


def _rebase(v):
    """Face and vertex numbers from 1-based (OBJ) to 0-based, as `mc.check(base=0)` gives."""
    sh = lambda xs: [x - 1 for x in xs]
    c = v["checks"]
    c["indices"]["out_of_range_faces"] = sh(c["indices"]["out_of_range_faces"])
    c["indices"]["repeated_index_faces"] = sh(c["indices"]["repeated_index_faces"])
    c["degenerate"]["faces"] = sh(c["degenerate"]["faces"])
    for a, b in (("edges", "boundary"), ("edges", "non_manifold"), ("orientation", "edges")):
        for e in c[a][b]:
            e["edge"] = sh(e["edge"])
            e["faces"] = sh(e["faces"])
    c["self_intersection"]["pairs"] = [sh(d) for d in c["self_intersection"]["pairs"]]
    c["pinched_vertices"]["vertices"] = sh(c["pinched_vertices"]["vertices"])
    v["warnings"]["isolated_vertices"] = sh(v["warnings"]["isolated_vertices"])
    return v


def lean_check(verts, tris, timeout=None):
    """The proved checker's result for vertices and 0-based triangles, numbered 0-based like
    `check_object`'s, or None if this build has no proved checker. The coordinates go to it
    as shortest round-trip decimals, which it reads back to the same doubles."""
    exe = lean_path()
    if exe is None:
        return None
    with tempfile.TemporaryDirectory(prefix="meshcheck-") as d:
        path = os.path.join(d, "mesh.obj")
        with open(path, "w", encoding="ascii", newline="\n") as f:
            f.write("".join(f"v {x!r} {y!r} {z!r}\n" for x, y, z in verts))
            f.write("".join(f"f {a + 1} {b + 1} {c + 1}\n" for a, b, c in tris))
        flags = subprocess.CREATE_NO_WINDOW if sys.platform == "win32" else 0
        p = subprocess.run([exe, "--json", path], capture_output=True, text=True,
                           timeout=timeout, creationflags=flags)
    if p.returncode not in (0, 1):
        raise RuntimeError(f"the proved checker failed: {(p.stderr or p.stdout).strip()}")
    return _rebase(json.loads(p.stdout))


def _verdicts(r):
    return {"ok": r["ok"], "checks": r["checks"], "warnings": r["warnings"]}


def _check_mesh(mesh, matrix=None, verify=True):
    verts, tris, polys = mesh_arrays(mesh)
    world = [tuple(matrix @ v.co) for v in mesh.vertices] if matrix is not None else None
    # the checks use the stored coordinates; the summary speaks in world coordinates
    r = mc.check(verts, tris, base=0, summary=True, summary_numbers=False, summary_vertices=world)
    # "proved": None (not run or not bundled), else whether the proved checker says OK and
    # whether the fast checker's results are exactly the same
    r["proved"] = None
    if verify:
        lean = lean_check(verts, tris)
        if lean is not None:
            r["proved"] = {"ok": lean["ok"], "agrees": _verdicts(lean) == _verdicts(r)}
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


def ok(r):
    """The verdict: the proved checker's when it ran, else the fast checker's."""
    return r["proved"]["ok"] if r.get("proved") else r["ok"]


def proved_line(r):
    """One line on who gave the verdict."""
    p = r.get("proved")
    if p is None:
        return "fast checker only (the proved checker did not run)"
    if p["agrees"]:
        return "verified by the proved checker (Lean); the fast checker agrees"
    return ("CHECKERS DISAGREE: the proved checker (Lean) says " + ("OK" if p["ok"] else "NG")
            + ", the fast checker " + ("OK" if r["ok"] else "NG")
            + "; trust the proved checker (the details below come from the fast one) "
            "and please report this mesh")


def summary(r):
    if r.get("proved") and not r["proved"]["agrees"]:
        return ("OK" if r["proved"]["ok"] else "NG") + ": checkers disagree, see the console"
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


def feedback(obj=None, use_modifiers=True, depsgraph=None, verify=True):
    """What is wrong with a mesh object, as text for a language model or a person.

    Checks the object as it would be exported (modifiers applied, unless use_modifiers=False)
    and says, for each problem, what it is and where it is in world coordinates. When the
    indices are those of the object's own mesh (no modifiers, or use_modifiers=False) it also
    names the Blender vertices / edges / polygons involved (0-based, as in bmesh and
    mesh.vertices). The checks are exact; nothing in the scene is changed. With `verify`
    (default) the verdict comes from the proved checker, and the second line says so.
    """
    obj = obj or bpy.context.active_object
    if obj is None:
        return "meshcheck: no object given and no active object"
    if obj.type != "MESH":
        return f"meshcheck: {obj.name!r} is a {obj.type.lower()}, not a mesh"
    applied = use_modifiers and _has_modifiers(obj)
    try:
        r = check_object(obj, use_modifiers=applied, depsgraph=depsgraph, verify=verify)
    except (ValueError, RuntimeError, OSError, subprocess.SubprocessError) as e:
        return f'Object "{obj.name}": cannot be checked: {e}'
    s = r["summary"]
    m = s["mesh"]
    how = "modifiers applied, " if applied else ""
    out = [f'Object "{obj.name}" ({how}world coordinates): {s["message"]}', f"  {proved_line(r)}"]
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


def feedback_all(objects=None, use_modifiers=True, verify=True):
    """`feedback` for several mesh objects (default: every visible mesh object in the scene),
    then which of them touch or overlap each other (`between_objects`)."""
    if objects is None:
        objects = [o for o in bpy.context.scene.objects if o.type == "MESH" and o.visible_get()]
    if not objects:
        return "meshcheck: no mesh objects"
    dg = bpy.context.evaluated_depsgraph_get()
    out = [feedback(o, use_modifiers, dg, verify) for o in objects]
    if len(objects) > 1:
        out.append(_between_text(objects, use_modifiers, dg, verify))
    return "\n".join(out)


# --- between objects ---

def _world_triangles(obj, use_modifiers, depsgraph):
    """World-space vertex coordinates (doubles), triangles, their polygons, and whether the
    modifiers were applied."""
    import numpy as np
    applied = use_modifiers and _has_modifiers(obj)
    ev = obj.evaluated_get(depsgraph) if applied else None
    mesh = ev.to_mesh() if applied else obj.data
    try:
        mesh.calc_loop_triangles()
        co = np.empty(len(mesh.vertices) * 3, dtype=np.float32)
        mesh.vertices.foreach_get("co", co)
        tris = np.empty(len(mesh.loop_triangles) * 3, dtype=np.int64)
        mesh.loop_triangles.foreach_get("vertices", tris)
        polys = np.empty(len(mesh.loop_triangles), dtype=np.int64)
        mesh.loop_triangles.foreach_get("polygon_index", polys)
    finally:
        if applied:
            ev.to_mesh_clear()
    m = np.array(obj.matrix_world, dtype=np.float64)
    world = co.reshape(-1, 3).astype(np.float64) @ m[:3, :3].T + m[:3, 3]
    return world, tris.reshape(-1, 3), polys, applied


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
    import numpy as np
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


def _num(x):
    """6 significant digits, as the summaries give them."""
    return float(f"{x:.5e}") + 0.0 if x else 0.0


def _between_text(objects, use_modifiers, depsgraph, verify):
    head = "Between objects (world coordinates): "
    try:
        r = between_objects(objects, use_modifiers, depsgraph, verify)
    except (ValueError, RuntimeError, OSError, subprocess.SubprocessError) as e:
        return head + f"cannot be checked: {e}"
    pairs = r["pairs"]
    n = len(objects)
    if not pairs:
        out = [head + f"no two of the {n} objects touch or overlap"]
    else:
        out = [head + f"{len(pairs)} pair" + ("" if len(pairs) == 1 else "s")
               + " of objects touch or overlap (fine for parts meant to touch or be joined; "
               "not for objects meant to stay apart, or to be exported together as one solid)"]
    p = r["proved"]
    if p is None:
        out.append("  fast checker only (the proved checker did not run)")
    elif p["agrees"]:
        out.append("  verified by the proved checker (Lean); the fast checker agrees")
    else:
        out.append("  CHECKERS DISAGREE: the pairs below are the proved checker's (Lean); "
                   "please report this scene")
    for (i, j), tu in pairs.items():
        a, b = objects[i], objects[j]
        c = r["around"][(i, j)]
        line = (f'  - "{a.name}" and "{b.name}": {len(tu)} triangle pair'
                + ("" if len(tu) == 1 else "s")
                + f", around ({', '.join(str(_num(x)) for x in c)})")
        refs = []
        for k, ob, ts in ((i, a, [t for t, _ in tu]), (j, b, [u for _, u in tu])):
            if not r["applied"][k]:
                polys = r["polygons"][k]
                refs.append(f'polygons {_ids(int(polys[t]) for t in ts)} of "{ob.name}"')
        out.append(line + (f" [Blender {'; '.join(refs)}]" if refs else ""))
    return "\n".join(out)
