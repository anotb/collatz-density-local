module

public import Mathlib.Data.Nat.Basic

/-!
# Integer audit of the normal probability table

The logarithm uses a mantissa scaled by `2^128`. Each squaring doubles the
precision in the exponent scale and emits one more binary digit. Lower and
upper bounds use opposite rounding, including at initialization.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Gauss

namespace LogBits

def scale : ℕ := 2 ^ 128

def rounded (up : Bool) (m d : ℕ) : ℕ :=
  if up then (m + d - 1) / d else m / d

def walk (up : Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, k, _ => if up then k + 1 else k
  | n + 1, k, y =>
    let t := y * y
    let b := if 2 * scale * scale ≤ t then 1 else 0
    walk up n (2 * k + b) (rounded up t (2 ^ b * scale))

end LogBits

/-- Directed approximation of `2^n * log₂ x` for positive integer `x`. -/
def logBits (x : ℕ) (up : Bool) (n : ℕ) : ℕ :=
  let p := Nat.log2 x
  LogBits.walk up n p (LogBits.rounded up (LogBits.scale * x) (2 ^ p))

/-- Numerator of the quadratic term in the normal log probability.
The length is in units of 1/512 and the natural log of 2 in units of 10⁻²³. -/
def cellNumerator (i : ℕ) : ℕ :=
  ((i - 3072) + (3072 - i)) ^ 2 * 10 ^ 23 * 2 ^ 28

/-- Compare both proposed charges in units of 1/65536 bit. The exact
probability is at most one, so zero is always valid as a lower charge. -/
def auditCell (y Y l0 u0 i l u a b : ℕ) : Bool :=
  let v := cellNumerator i
  let q := v / (2 * 512 ^ 2 * Y)
  let Q := LogBits.rounded true v (2 * 512 ^ 2 * y)
  decide (0 < y ∧ 0 < l0 ∧ 0 < l ∧
    (a = 0 ∨ 4096 * a + logBits u true 28 ≤ 2 ^ 28 + logBits l0 false 28 + q) ∧
    2 ^ 28 + logBits u0 true 28 + Q ≤ 4096 * b + logBits l false 28)

end CollatzLocal.Narrow.Gauss
end
