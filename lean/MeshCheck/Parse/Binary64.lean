module

@[expose] public section

/-!
# Decimal text → the exact value of the nearest IEEE-754 double

Trusted (see TRUSTED_BASE.md): this file is not proved. It does not use Lean's `Float`:
the decimal is read as an exact rational and rounded to binary64 with rational arithmetic,
round-to-nearest, ties-to-even, as IEEE-754 does by default.
-/

namespace MeshCheck.Parse

local notation "ℕ" => Nat
local notation "ℤ" => Int
local notation "ℚ" => Rat

/-- `2 ^ z` as a rational, for any integer `z`. -/
def pow2 (z : ℤ) : ℚ :=
  if 0 ≤ z then (2 : ℚ) ^ z.toNat else 1 / (2 : ℚ) ^ (-z).toNat

/-- Round `x ≥ 0` to the nearest natural number, ties to even. -/
def roundHalfEven (x : ℚ) : ℕ :=
  let fl := x.floor.toNat
  let frac := x - fl
  if frac < 1 / 2 then fl
  else if 1 / 2 < frac then fl + 1
  else if fl % 2 = 0 then fl else fl + 1

/-- The binary64 value nearest to `q` (ties to even); `none` if it rounds to ±infinity.
Signed zero is not kept: `-0.0` is `0`. -/
def roundBinary64 (q : ℚ) : Option ℚ :=
  if q = 0 then some 0 else
  let a := if q < 0 then -q else q
  -- 2^e ≤ a < 2^(e+1)
  let e0 : ℤ := (Nat.log2 a.num.natAbs : ℤ) - (Nat.log2 a.den : ℤ)
  let e := if a < pow2 e0 then e0 - 1 else e0
  -- spacing of binary64 values near a: 53-bit significand, subnormals below 2^-1022
  let ulp : ℤ := max (e - 52) (-1074)
  let v := (roundHalfEven (a / pow2 ulp) : ℚ) * pow2 ulp
  if pow2 1024 ≤ v then none else some (if q < 0 then -v else v)

/-- Read a decimal number `[+-]digits[.digits][(e|E)[+-]digits]` as an exact rational.
At least one digit is needed before or after the point. -/
def parseDecimal (s : String) : Option ℚ := do
  let cs := s.toList
  let (neg, cs) := match cs with
    | '-' :: r => (true, r)
    | '+' :: r => (false, r)
    | r => (false, r)
  let intDigits := cs.takeWhile Char.isDigit
  let cs := cs.drop intDigits.length
  let (fracDigits, cs) := match cs with
    | '.' :: r => (r.takeWhile Char.isDigit, r.drop (r.takeWhile Char.isDigit).length)
    | r => ([], r)
  if intDigits.isEmpty && fracDigits.isEmpty then none
  let exp ← match cs with
    | [] => some (0 : ℤ)
    | c :: r =>
      if c != 'e' && c != 'E' then none else
      let (eneg, r) := match r with
        | '-' :: t => (true, t)
        | '+' :: t => (false, t)
        | t => (false, t)
      if r.isEmpty || !r.all Char.isDigit then none
      else
        let v : ℤ := (String.ofList r).toNat!
        some (if eneg then -v else v)
  let digits := intDigits ++ fracDigits
  let mant : ℕ := digits.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0
  let e10 : ℤ := exp - fracDigits.length
  if mant = 0 then return 0
  -- Keep 10^|e10| small: far outside the binary64 range the result is fixed anyway.
  let len : ℤ := digits.length
  if e10 > 400 then return (if neg then -1 else 1) * (2 : ℚ) ^ 1100  -- overflows
  if e10 < -(len + 400) then return 0                                   -- rounds to 0
  let v : ℚ := if 0 ≤ e10 then (mant : ℚ) * 10 ^ e10.toNat else (mant : ℚ) / 10 ^ (-e10).toNat
  return if neg then -v else v

/-- Decimal text → exact value of the nearest double. Errors for malformed text, `nan`, `inf`
and values that round to ±infinity. -/
def parseDouble (s : String) : Except String ℚ :=
  match parseDecimal s with
  | none => .error s!"not a decimal number: {s}"
  | some q => match roundBinary64 q with
    | none => .error s!"too large for a double: {s}"
    | some v => .ok v

end MeshCheck.Parse
