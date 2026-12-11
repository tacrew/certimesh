# Compared with a floating-point checker

(Japanese: DEMO.ja.md)

`scripts/naive_check.py` (NumPy, about 50 lines) is a straightforward checker that computes cross
products in doubles. A face is degenerate when its cross product has length 0 (default) or at
most `--eps`. The edge checks are combinatorial and agree with the Lean version; only the
degeneracy verdicts differ.

To reproduce:

```
python3 -m venv .venv && .venv/bin/pip install numpy
.venv/bin/python scripts/naive_check.py tests/<name>.obj [--eps 1e-12]
lean/.lake/build/bin/meshcheck tests/<name>.obj
```

## Results

| Test | Exact (Lean) | doubles, cross product = 0 | doubles, length ≤ 1e-12 |
|---|---|---|---|
| `near_degenerate_float_zero` | OK (no degenerate face) | NG: face 1 wrongly degenerate | NG: faces 1 and 3 wrongly degenerate |
| `near_degenerate_exact_zero` | NG (face 1 degenerate) | OK: misses face 1 | NG (face 1 right, but face 3 wrongly degenerate too) |

### `near_degenerate_float_zero`: not degenerate, but the cross product is 0 in doubles

Face 1 is `(0,0,0)`, `(1+2⁻⁵¹, 1+2⁻⁵², 0)`, `(1+2⁻⁵², 1, 0)` (`1.0000000000000004` and so on in
the file). The z component of its cross product is exactly

    (1+2⁻⁵¹)·1 − (1+2⁻⁵²)² = −2⁻¹⁰⁴

which is not 0. In doubles `(1+2⁻⁵²)²` rounds to `1+2⁻⁵¹`, and the difference comes out exactly 0.

### `near_degenerate_exact_zero`: exactly on a line, but the cross product is not 0 in doubles

Face 1 is `(4,5,0)`, `(−a·4, −a·5, 0)`, `(0,0,0)` (a = 9·2⁻⁵⁴ ≈ 5e-16). All three points lie on
the line through the origin in direction `(4,5,0)`, and the exact cross product is 0. In doubles
each component of `r − p` is rounded on its own, the ratio breaks, and the z component comes out
as `3.55e-15`.

### A tolerance (eps) does not fix it

With `--eps 1e-12` face 1 is degenerate in both files, but so is face 3 (a thin but valid
triangle joining `(0,0,0)`, a very close point and `(0,0,1)`, with a cross product of length
3e-16 to 3e-15). A tolerance only brings in another definition of "degenerate", and whatever
value is chosen, meshes can be built where it disagrees with the exact verdict.
