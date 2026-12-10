"""Tests of the Python module. Run: python rust/python/tests/test_meshcheck.py (after installing)."""
import os
import meshcheck

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..")
V = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)]
TET = [(0, 2, 1), (0, 1, 3), (1, 2, 3), (2, 0, 3)]

def test_closed():
    r = meshcheck.check(V, TET)
    assert r["ok"] and all(c["ok"] for c in r["checks"].values())

def test_hole_zero_based():
    r = meshcheck.check(V, TET[:3])
    assert not r["ok"]
    assert r["checks"]["edges"]["boundary"] == [
        {"edge": [0, 2], "faces": [0]}, {"edge": [0, 3], "faces": [1]}, {"edge": [2, 3], "faces": [2]}]

def test_one_based():
    r = meshcheck.check(V, [tuple(i + 1 for i in f) for f in TET[:3]], base=1)
    assert r["checks"]["edges"]["boundary"][0] == {"edge": [1, 3], "faces": [1]}

def test_bad_indices_zero_based():
    r = meshcheck.check(V, [(0, 0, 1), (0, 9, 2), (-1, 1, 2)])
    assert r["checks"]["indices"]["repeated_index_faces"] == [0]
    assert r["checks"]["indices"]["out_of_range_faces"] == [1, 2]

def test_obj_files():
    r = meshcheck.check_obj(os.path.join(ROOT, "tests", "near_degenerate_float_zero.obj"))
    assert r["ok"]
    r = meshcheck.check_obj(os.path.join(ROOT, "tests", "near_degenerate_exact_zero.obj"))
    assert r["checks"]["degenerate"]["faces"] == [1]

def test_self_intersection_zero_based():
    # a second tetrahedron through the first
    W = V + [(0.25, 0.25, 0.25), (1.25, 0.25, 0.25), (0.25, 1.25, 0.25), (0.25, 0.25, 1.25)]
    r = meshcheck.check(W, TET + [tuple(i + 4 for i in f) for f in TET])
    assert not r["ok"] and not r["checks"]["self_intersection"]["ok"]
    assert r["checks"]["watertight"]["ok"]
    pairs = r["checks"]["self_intersection"]["pairs"]
    assert pairs and all(0 <= a < 4 <= b < 8 for a, b in pairs)

def test_errors():
    for bad in [lambda: meshcheck.check([(float("nan"), 0, 0)], []),
                lambda: meshcheck.check(V, TET, base=2),
                lambda: meshcheck.check_obj(os.path.join(ROOT, "tests", "quad.obj"))]:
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
