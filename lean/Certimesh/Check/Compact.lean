-- SPDX-License-Identifier: GPL-3.0-or-later
module

public import Certimesh.Spec.Mesh

@[expose] public section

/-!
# The mesh as the program holds it

Every coordinate of a mesh read from OBJ, STL or PLY is a double (a float32 or an integer of
at most 32 bits is one too), so the program keeps each as the 64-bit pattern of that double:
24 bytes per vertex, where a `Point` of three rationals with big numerators takes a few hundred.
`CMesh.toMesh` is the mesh the bits stand for, the one the theorems are about; the checker
makes points from the bits only where it reads them (`CMesh.get`).
-/

namespace Certimesh.Check

open Spec

local notation "ℕ" => Nat
local notation "ℤ" => Int
local notation "ℚ" => Rat

/-- Vertex coordinates as binary64 bit patterns, x y z per vertex, little-endian; and the
faces. -/
structure CMesh where
  coords : ByteArray
  faces : List Face

/-- The 8 bytes at `o`, little-endian. -/
def u64At (b : ByteArray) (o : ℕ) : UInt64 :=
  b[o]!.toUInt64 ||| (b[o + 1]!.toUInt64 <<< 8) ||| (b[o + 2]!.toUInt64 <<< 16) |||
    (b[o + 3]!.toUInt64 <<< 24) ||| (b[o + 4]!.toUInt64 <<< 32) ||| (b[o + 5]!.toUInt64 <<< 40) |||
    (b[o + 6]!.toUInt64 <<< 48) ||| (b[o + 7]!.toUInt64 <<< 56)

/-- The exact value of a finite binary64 bit pattern (sign, 11-bit exponent, 52-bit fraction;
the exponent field 0 marks subnormals). -/
def ofBinary64 (bits : UInt64) : ℚ :=
  let e := ((bits >>> 52) &&& 0x7FF).toNat
  let f := (bits &&& 0xFFFFFFFFFFFFF).toNat
  let mant : ℕ := if e = 0 then f else f + 2 ^ 52
  -- the value is mant · 2^(ex - 1075)
  let ex : ℕ := if e = 0 then 1 else e
  let v : ℚ := if 1075 ≤ ex then ((mant * 2 ^ (ex - 1075) : ℕ) : ℚ)
    else mkRat mant (2 ^ (1075 - ex))
  if bits >>> 63 = 1 then -v else v

namespace CMesh

variable (c : CMesh)

/-- The number of vertices. -/
def n : ℕ := c.coords.size / 24

/-- Vertex `i` (0-based) as a point. -/
def pointAt (i : ℕ) : Point :=
  ⟨ofBinary64 (u64At c.coords (24 * i)), ofBinary64 (u64At c.coords (24 * i + 8)),
    ofBinary64 (u64At c.coords (24 * i + 16))⟩

/-- All vertices as points. -/
def points : List Point := (List.range c.n).map c.pointAt

/-- The mesh the bits stand for. -/
def toMesh : Mesh := ⟨c.points, c.faces⟩

/-- Vertex number `i` (1-based), made from its bits. -/
def get : ℕ → Option Point
  | 0 => none
  | i + 1 => if i < c.n then some (c.pointAt i) else none

end CMesh

end Certimesh.Check
