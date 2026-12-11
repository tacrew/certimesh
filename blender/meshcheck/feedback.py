"""What is wrong with mesh objects, as text for a language model or a person."""

import subprocess

import bpy

from .between import between_objects
from .checkers import MAX_PAIRS, check_object, proved_line
from .mesh import has_modifiers

LIST = 30


def ids(xs):
    xs = sorted(set(xs))
    shown = ", ".join(str(x) for x in xs[:LIST])
    return shown + (f", … ({len(xs)} in all)" if len(xs) > LIST else "")


def _blender_refs(r, p):
    """Blender element indices for one summary problem (0-based)."""
    polys = r["triangle_polygons"]
    kind = p["kind"]
    if kind == "non_manifold_edges":
        return f"Blender edges {ids(r['select']['non_manifold'])}"
    if "faces" in p:
        return f"Blender polygons {ids(polys[k - 1] for k in p['faces'])}"
    if "vertices" in p:
        return f"Blender vertices {ids(v - 1 for v in p['vertices'])}"
    return ""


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
    applied = use_modifiers and has_modifiers(obj)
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
            refs = f"Blender vertices {ids(r['select']['isolated'])}"
        out.append(f"  - [warning] {w['message']}" + (f" [{refs}]" if refs else ""))
    if obj.matrix_world.determinant() < 0:
        out.append("  - [warning] the object has a negative scale: in world space its faces are "
                   "wound the other way (normals point inward) unless the scale is applied or "
                   "the exporter corrects it")
    return "\n".join(out)


def feedback_all(objects=None, use_modifiers=True, verify=True):
    """`feedback` for several mesh objects (default: every visible mesh object in the scene),
    then which of them touch, overlap or nest (`between_objects`)."""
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

def _num(x):
    """6 significant digits, as the summaries give them."""
    return float(f"{x:.5e}") + 0.0 if x else 0.0


def _between_text(objects, use_modifiers, depsgraph, verify):
    """The "Between objects" section of `feedback_all`."""
    head = "Between objects (world coordinates): "
    try:
        r = between_objects(objects, use_modifiers, depsgraph, verify)
    except (ValueError, RuntimeError, OSError, subprocess.SubprocessError) as e:
        return head + f"cannot be checked: {e}"
    rel = r["relation"]
    n = len(objects)
    if not rel:
        out = [head + f"no two of the {n} objects touch, overlap or nest"]
    else:
        count = lambda k: sum(v == k for v in rel.values())
        what = ", ".join(x for x in (f"{count('cross')} overlap (their surfaces cross)" if count("cross") else "",
                                      f"{count('inside')} one inside the other" if count("inside") else "",
                                      f"{count('touch')} only touch" if count("touch") else "") if x)
        out = [head + f"{len(rel)} pair" + ("" if len(rel) == 1 else "s")
               + f" of objects: {what} (fine for parts meant to touch or be joined; "
               "not for objects meant to stay apart, or to be exported together as one solid)"]
    if r.get("truncated"):
        out.append(f"  only the first {MAX_PAIRS} intersecting triangle pairs were looked for and there are "
                   "more: objects that meet elsewhere may be missing above")
    p = r["proved"]
    if p is None:
        out.append(f"  fast checker only ({r.get('proved_note') or 'the proved checker did not run'})")
    elif p["agrees"]:
        out.append("  which surfaces meet: verified by the proved checker (Lean); the fast checker "
                   "agrees (overlap / inside / touch: worked out here with exact arithmetic, not proved)")
    else:
        out.append("  CHECKERS DISAGREE: the pairs below are the proved checker's (Lean); "
                   "please report this scene")
    for (i, j), how in rel.items():
        a, b = objects[i], objects[j]
        tu = r["pairs"].get((i, j), [])
        c = r["around"][(i, j)]
        if how == "inside":
            o = r["outer"][(i, j)]
            inner, outer = (b, a) if o == i else (a, b)
            head2 = f'  - "{inner.name}" is inside "{outer.name}"'
        else:
            head2 = f'  - "{a.name}" and "{b.name}" ' + (
                "overlap (surfaces cross)" if how == "cross" else "touch (surfaces meet without crossing)")
        line = (head2 + (f": {len(tu)} triangle pair" + ("" if len(tu) == 1 else "s") if tu
                         else ": surfaces do not meet")
                + f", around ({', '.join(str(_num(x)) for x in c)})")
        refs = []
        for k, ob, ts in ((i, a, [t for t, _ in tu]), (j, b, [u for _, u in tu])):
            if ts and not r["applied"][k]:
                polys = r["polygons"][k]
                refs.append(f'polygons {ids(int(polys[t]) for t in ts)} of "{ob.name}"')
        out.append(line + (f" [Blender {'; '.join(refs)}]" if refs else ""))
    return "\n".join(out)
