# SPDX-License-Identifier: GPL-3.0-or-later
"""Paths and small helpers shared by the scripts in this folder."""
import os
from fractions import Fraction

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = os.path.join(ROOT, "lean", ".lake", "build", "bin", "certimesh")
RUST = os.path.join(ROOT, "rust", "target", "release", "certimesh-rs")


def num(x):
    """A coordinate as text that reads back as the same double."""
    x = float(x)
    return "0" if x == 0 else repr(x)


def vol6(p, q, r, s):
    """Six times the signed volume of the tetrahedron p q r s, exactly."""
    u = [Fraction(q[i]) - Fraction(p[i]) for i in range(3)]
    v = [Fraction(r[i]) - Fraction(p[i]) for i in range(3)]
    w = [Fraction(s[i]) - Fraction(p[i]) for i in range(3)]
    return (u[0] * (v[1] * w[2] - v[2] * w[1]) + u[1] * (v[2] * w[0] - v[0] * w[2])
            + u[2] * (v[0] * w[1] - v[1] * w[0]))
