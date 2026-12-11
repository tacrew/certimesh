# SPDX-License-Identifier: GPL-3.0-or-later
"""Tests of the Python module. Run: python rust/python/tests/test_certimesh.py (after installing)."""
import os
import certimesh

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..")
V = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)]
TET = [(0, 2, 1), (0, 1, 3), (1, 2, 3), (2, 0, 3)]

def test_closed():
    r = certimesh.check(V, TET)
    assert r["ok"] and all(c["ok"] for c in r["checks"].values())

def test_hole_zero_based():
    r = certimesh.check(V, TET[:3])
    assert not r["ok"]
    assert r["checks"]["edges"]["boundary"] == [
        {"edge": [0, 2], "faces": [0]}, {"edge": [0, 3], "faces": [1]}, {"edge": [2, 3], "faces": [2]}]

def test_one_based():
    r = certimesh.check(V, [tuple(i + 1 for i in f) for f in TET[:3]], base=1)
    assert r["checks"]["edges"]["boundary"][0] == {"edge": [1, 3], "faces": [1]}

def test_bad_indices_zero_based():
    r = certimesh.check(V, [(0, 0, 1), (0, 9, 2), (-1, 1, 2)])
    assert r["checks"]["indices"]["repeated_index_faces"] == [0]
    assert r["checks"]["indices"]["out_of_range_faces"] == [1, 2]

def test_obj_files():
    r = certimesh.check_obj(os.path.join(ROOT, "tests", "near_degenerate_float_zero.obj"))
    assert r["ok"]
    r = certimesh.check_obj(os.path.join(ROOT, "tests", "near_degenerate_exact_zero.obj"))
    assert r["checks"]["degenerate"]["faces"] == [1]

def test_self_intersection_zero_based():
    # a second tetrahedron through the first
    W = V + [(0.25, 0.25, 0.25), (1.25, 0.25, 0.25), (0.25, 1.25, 0.25), (0.25, 0.25, 1.25)]
    r = certimesh.check(W, TET + [tuple(i + 4 for i in f) for f in TET])
    assert not r["ok"] and not r["checks"]["self_intersection"]["ok"]
    assert r["checks"]["watertight"]["ok"]
    pairs = r["checks"]["self_intersection"]["pairs"]
    assert pairs and all(0 <= a < 4 <= b < 8 for a, b in pairs)

def test_summary():
    # the tetrahedron with face 0 reversed
    faces = [TET[0][::-1]] + list(TET[1:])
    r = certimesh.check(V[:4], faces, summary=True)
    s = r["summary"]
    assert not s["ok"] and [p["kind"] for p in s["problems"]] == ["flipped_faces"], s
    assert s["problems"][0]["faces"] == [1] and "(faces 1)" in s["problems"][0]["message"]
    moved = [(x + 10, y, z) for x, y, z in V[:4]]
    s = certimesh.check(V[:4], faces, summary=True, summary_numbers=False,
                        summary_vertices=moved)["summary"]
    assert "(faces" not in s["problems"][0]["message"], s
    assert s["mesh"]["bbox"][0][0] == 10
    r = certimesh.check_stl(os.path.join(ROOT, "tests", "stl_two_cubes_corner.stl"))
    assert r["summary"]["problems"][0]["kind"] == "pinched_vertex"
    r = certimesh.check_ply(os.path.join(ROOT, "tests", "ply_cube_le_double.ply"))
    assert r["ok"] and r["faces"] == 12, r

def box(lo, hi, base):
    """A closed axis-aligned box: 8 vertices, 12 outward triangles numbered from `base`."""
    (x0, y0, z0), (x1, y1, z1) = lo, hi
    v = [(x, y, z) for z in (z0, z1) for y in (y0, y1) for x in (x0, x1)]
    q = [(0, 2, 3, 1), (4, 5, 7, 6), (0, 1, 5, 4), (2, 6, 7, 3), (0, 4, 6, 2), (1, 3, 7, 5)]
    f = [t for a, b, c, d in q for t in ((a, b, c), (a, c, d))]
    return v, [tuple(i + base for i in t) for t in f]


def test_summary_intersections_per_pair_of_parts():
    # a plate with two posts poking into it from below: one problem per post, located where
    # the post meets the plate (not at the plate's centre)
    V, F = [], []
    for lo, hi in [((0, 0, 1), (10, 4, 1.5)), ((1, 1, 0), (2, 2, 1.2)), ((8, 2, 0), (9, 3, 1.2))]:
        v, f = box(lo, hi, len(V))
        V += v
        F += f
    s = certimesh.check(V, F, summary=True)["summary"]
    ps = [p for p in s["problems"] if p["kind"] == "self_intersection"]
    assert sorted(p["shells"] for p in ps) == [[1, 2], [1, 3]], ps
    for p in ps:
        assert "if they are meant to be one solid, merge them" in p["message"], p["message"]
        (x0, y0, z0), (x1, y1, z1) = p["bbox"]
        assert 1 <= z0 and z1 <= 1.2 and x1 - x0 <= 1 and y1 - y0 <= 1, p["bbox"]


def test_numpy_arrays():
    """Arrays are read straight from memory, with the same results as lists."""
    import numpy as np
    from fractions import Fraction
    sys_v = [(0.1, 0.0, 0.0), (1.0, 0.3, 0.0), (0.0, 1.0, 0.7), (0.2, 0.0, 1.0)]
    want = certimesh.check(sys_v, TET, summary=True, summary_vertices=V)
    for vt in (np.float64,):
        for ft in (np.int64, np.int32, np.uint32):
            v, f = np.array(sys_v, dtype=vt), np.array(TET, dtype=ft)
            assert certimesh.check(v, f, summary=True, summary_vertices=np.array(V, float)) == want
            assert certimesh.check(v.ravel(), f.ravel(), summary=True, summary_vertices=V) == want
    # not contiguous: every other row of a larger array
    big = np.zeros((8, 3)); big[::2] = sys_v
    assert certimesh.check(big[::2], np.array(TET)[:, :], summary=True, summary_vertices=V) == want
    # float32 values are taken exactly (as doubles)
    v32 = np.array(sys_v, dtype=np.float32)
    assert certimesh.check(v32, TET) == certimesh.check(v32.astype(np.float64).tolist(), TET)
    assert Fraction(float(v32[0, 0])) != Fraction(1, 10)
    for bad in [lambda: certimesh.check(np.zeros(7), TET), lambda: certimesh.check(V, np.zeros(4, np.int64))]:
        try:
            bad()
        except ValueError:
            continue
        raise AssertionError("no ValueError")

def test_errors():
    for bad in [lambda: certimesh.check([(float("nan"), 0, 0)], []),
                lambda: certimesh.check(V, TET, base=2),
                lambda: certimesh.check_obj(os.path.join(ROOT, "tests", "quad.obj"))]:
        try:
            bad()
        except ValueError:
            continue
        raise AssertionError("no ValueError")

if __name__ == "__main__":
    for name, f in list(globals().items()):
        if name.startswith("test_"):
            f()
    print("python tests ok")
