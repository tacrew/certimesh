-- SPDX-License-Identifier: GPL-3.0-or-later
module

@[expose] public section

/-!
# Decimal text → the exact value of the nearest IEEE-754 double

Trusted (see docs/proofs.md, "What is trusted"): this file is not proved. It does not use Lean's `Float`:
the decimal is read as an exact fraction of natural numbers and rounded to binary64 with
integer arithmetic (one division with remainder), round-to-nearest, ties-to-even, as
IEEE-754 does by default.
-/

namespace Certimesh.Parse

local notation "ℕ" => Nat
local notation "ℤ" => Int
local notation "ℚ" => Rat

/-- `2 ^ z` as a rational, for any integer `z`. -/
def pow2 (z : ℤ) : ℚ :=
  if 0 ≤ z then ((2 ^ z.toNat : ℕ) : ℚ) else mkRat 1 (2 ^ (-z).toNat)

/-- `n ≥ 0` rounded to binary64, `n = num / den` (`den > 0`), with significand spacing `2^ulp`:
`round(n / 2^ulp) · 2^ulp`, ties to even; `none` if that is `2^1024` or more. -/
def roundAt (num den : ℕ) (ulp : ℤ) : Option ℚ :=
  let (a, b) := if 0 ≤ ulp then (num, den <<< ulp.toNat) else (num <<< (-ulp).toNat, den)
  let q := a / b
  let r := a % b
  let k := if 2 * r < b then q else if b < 2 * r then q + 1 else if q % 2 = 0 then q else q + 1
  if k = 0 then some 0
  else if 1024 ≤ (Nat.log2 k : ℤ) + ulp then none
  else some (if 0 ≤ ulp then ((k <<< ulp.toNat : ℕ) : ℚ) else mkRat k (2 ^ (-ulp).toNat))

/-- The double nearest to `num / den > 0` (ties to even); `none` if it rounds to infinity. -/
def roundBinary64 (num den : ℕ) : Option ℚ :=
  -- 2^e ≤ num / den < 2^(e+1): e is e0 or e0 - 1
  let e0 : ℤ := (Nat.log2 num : ℤ) - (Nat.log2 den : ℤ)
  let below := if 0 ≤ e0 then num < den <<< e0.toNat else num <<< (-e0).toNat < den
  let e := if below then e0 - 1 else e0
  -- spacing of binary64 values near it: 53-bit significand, subnormals below 2^-1022
  roundAt num den (max (e - 52) (-1074))

def isDigit (c : UInt8) : Bool := 48 ≤ c && c ≤ 57

/-- The parts of a decimal `[+-]digits[.digits][(e|E)[+-]digits]`: negative or not, its digits
as one number `mant`, the power of ten `e10` they are multiplied by, and how many digits there
are. At least one digit is needed before or after the point. -/
def decimalParts (s : String) : Option (Bool × ℕ × ℤ × ℕ) := Id.run do
  let b := s.toUTF8
  let mut i := 0
  let neg := b.size > 0 && b[0]! == 45
  if b.size > 0 && (b[0]! == 45 || b[0]! == 43) then i := 1
  let mut mant : ℕ := 0
  let mut digits : ℕ := 0
  while i < b.size && isDigit b[i]! do
    mant := mant * 10 + (b[i]! - 48).toNat
    digits := digits + 1
    i := i + 1
  let mut frac : ℕ := 0
  if i < b.size && b[i]! == 46 then
    i := i + 1
    while i < b.size && isDigit b[i]! do
      mant := mant * 10 + (b[i]! - 48).toNat
      frac := frac + 1
      i := i + 1
  if digits + frac = 0 then return none
  let mut exp : ℤ := 0
  if i < b.size then
    if b[i]! != 101 && b[i]! != 69 then return none
    i := i + 1
    let eneg := i < b.size && b[i]! == 45
    if i < b.size && (b[i]! == 45 || b[i]! == 43) then i := i + 1
    if i ≥ b.size then return none
    let mut v : ℕ := 0
    while i < b.size do
      if !isDigit b[i]! then return none
      v := v * 10 + (b[i]! - 48).toNat
      i := i + 1
    exp := if eneg then -(v : ℤ) else v
  return some (neg, mant, exp - (frac : ℤ), digits + frac)

/-- Decimal text → exact value of the nearest double. Errors for malformed text, `nan`, `inf`
and values that round to ±infinity. -/
def parseDouble (s : String) : Except String ℚ :=
  match decimalParts s with
  | none => .error s!"not a decimal number: {s}"
  | some (neg, mant, e10, len) =>
    let tooLarge := .error s!"too large for a double: {s}"
    if mant = 0 then .ok 0
    -- far outside the binary64 range the result is fixed: no need for 10^|e10| there
    else if e10 > 400 then tooLarge
    else if e10 < -((len : ℤ) + 400) then .ok 0
    else
      let r := if 0 ≤ e10 then roundBinary64 (mant * 10 ^ e10.toNat) 1
        else roundBinary64 mant (10 ^ (-e10).toNat)
      match r with
      | none => tooLarge
      | some v => .ok (if neg then -v else v)

/-- The binary64 bit pattern of `q`, which must be the value of a finite double (every
coordinate the parsers read is: a double, a float32 or an integer of at most 32 bits). Its
inverse is `Check.ofBinary64`. -/
def toBinary64 (q : ℚ) : UInt64 :=
  if q = 0 then 0 else
  let sign : UInt64 := if q < 0 then (1 : UInt64) <<< 63 else 0
  let N := q.num.natAbs
  let d := Nat.log2 q.den  -- q.den is 2^d
  let L := Nat.log2 N      -- |q| = N / 2^d, its leading bit 2^(L - d)
  if d ≤ L + 1022 then
    -- normal: biased exponent L - d + 1023, 52 fraction bits after the leading one
    let mant := if 52 ≤ L then N >>> (L - 52) else N <<< (52 - L)
    sign ||| ((L + 1023 - d).toUInt64 <<< 52) ||| (mant - 2 ^ 52).toUInt64
  else
    -- subnormal: |q| = f · 2^-1074
    sign ||| (N <<< (1074 - d)).toUInt64

/-- `b` with the 8 bytes of `x` appended, little-endian. -/
def pushU64 (b : ByteArray) (x : UInt64) : ByteArray :=
  (((((((b.push x.toUInt8).push (x >>> 8).toUInt8).push (x >>> 16).toUInt8).push
    (x >>> 24).toUInt8).push (x >>> 32).toUInt8).push (x >>> 40).toUInt8).push
    (x >>> 48).toUInt8).push (x >>> 56).toUInt8

/-- `b` with a vertex appended as the program holds it (`Check.CMesh`). -/
def pushVertex (b : ByteArray) (x y z : UInt64) : ByteArray := pushU64 (pushU64 (pushU64 b x) y) z

end Certimesh.Parse
