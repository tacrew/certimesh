"""The two checkers, with no UI. Triangle numbers map back to polygons.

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

from . import mesh as meshdata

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


def check_object(obj, use_modifiers=False, depsgraph=None, verify=True):
    """Check a mesh object. Returns the `meshcheck --json` dict (0-based; face numbers are
    triangle numbers) plus "select": for each check, the Blender polygon / edge / vertex
    indices to select, and "proved": the proved checker's verdict ({"ok", "agrees"}, or None
    when `verify` is False or no proved checker is bundled). Raises ValueError if the mesh
    cannot be checked (e.g. a NaN)."""
    if obj.type != "MESH":
        raise ValueError(f"{obj.name} is not a mesh")
    with meshdata.evaluated(obj, use_modifiers, depsgraph) as mesh:
        r = check_mesh(mesh, obj.matrix_world, verify)
    if use_modifiers:
        r["modifiers_applied"] = True  # element indices refer to the evaluated mesh
    return r


# --- the proved checker ---

LEAN_NAME = "meshcheck-lean.exe" if sys.platform == "win32" else "meshcheck-lean"

# Seconds the proved checker may take before the fast checker's verdict stands alone. It is
# slower than the fast one by about ten times, much more on meshes with millions of crossing
# pairs (each needs a proof); Blender waits meanwhile. Set it higher to wait longer.
PROVED_TIME_LIMIT = 120

# At most this many intersecting face pairs are looked for (by both checkers; the verdict is the
# same, and "truncated" says whether more exist). Overlapping wireframes or arrays can have
# hundreds of millions, which no one reads and whose list alone would fill the memory.
MAX_PAIRS = 100_000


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


def lean_check(verts, tris, timeout=None, max_pairs=None):
    """The proved checker's result for vertices (lists or n×3 arrays of doubles) and 0-based
    triangles, numbered 0-based like `check_object`'s, or None if this build has no proved
    checker. The coordinates go to it as shortest round-trip decimals, which it reads back to
    the same doubles."""
    exe = lean_path()
    if exe is None:
        return None
    if hasattr(verts, "tolist"):
        verts = verts.tolist()
    if hasattr(tris, "tolist"):
        tris = tris.tolist()
    with tempfile.TemporaryDirectory(prefix="meshcheck-") as d:
        path = os.path.join(d, "mesh.obj")
        with open(path, "w", encoding="ascii", newline="\n") as f:
            f.write("".join(["v %r %r %r\n" % tuple(v) for v in verts]))
            f.write("".join(["f %d %d %d\n" % (a + 1, b + 1, c + 1) for a, b, c in tris]))
        flags = subprocess.CREATE_NO_WINDOW if sys.platform == "win32" else 0
        cap = ["--max-pairs", str(max_pairs)] if max_pairs else []
        p = subprocess.run([exe, "--json", *cap, path], capture_output=True, text=True,
                           timeout=timeout, creationflags=flags)
    if p.returncode not in (0, 1):
        raise RuntimeError(f"the proved checker failed: {(p.stderr or p.stdout).strip()}")
    return _rebase(json.loads(p.stdout))


def proved_check(verts, tris):
    """`lean_check` within `PROVED_TIME_LIMIT`: (its result or None, why it is None or "")."""
    try:
        lean = lean_check(verts, tris, timeout=PROVED_TIME_LIMIT, max_pairs=MAX_PAIRS)
    except subprocess.TimeoutExpired:
        return None, f"the proved checker did not finish within {PROVED_TIME_LIMIT} s"
    return lean, "" if lean is not None else "no proved checker in this build"


def _verdicts(r):
    return {"ok": r["ok"], "checks": r["checks"], "warnings": r["warnings"]}


def check_mesh(mesh, matrix=None, verify=True):
    """`check_object` for a mesh; `matrix` (to world space) only moves the summary's places."""
    co, tris, polys = meshdata.read(mesh)
    verts, tl = co.tolist(), tris.tolist()
    wv = meshdata.world(co, matrix).tolist() if matrix is not None else None
    # the checks use the stored coordinates; the summary speaks in world coordinates
    r = mc.check(verts, tl, base=0, summary=True, summary_numbers=False, summary_vertices=wv,
                 max_pairs=MAX_PAIRS)
    # "proved": None (not run, not bundled or out of time: "proved_note" says which), else
    # whether the proved checker says OK and whether the fast checker's results are the same
    r["proved"], r["proved_note"] = None, "not asked for"
    if verify:
        lean, r["proved_note"] = proved_check(verts, tl)
        if lean is not None:
            r["proved"] = {"ok": lean["ok"], "agrees": _verdicts(lean) == _verdicts(r)}
    polys = polys.tolist()
    r["triangle_polygons"] = polys
    c = r["checks"]
    face = lambda ks: sorted({polys[k] for k in ks})
    edges = lambda es: meshdata.edge_indices(mesh, [tuple(x["edge"]) for x in es])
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
        return f"fast checker only ({r.get('proved_note') or 'the proved checker did not run'})"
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
