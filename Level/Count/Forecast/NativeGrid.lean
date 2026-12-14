module

public import Mathlib.Data.Nat.Basic

/-!
# Integer certificates for the two tilted profiles

A record contains a left endpoint, two heights, two child indices,
and three running integrals. Coordinates are in units of 2⁻¹⁵ and
heights in units of 2⁻⁶⁰. The last record is a sentinel.
-/

@[expose] public section
namespace CollatzLocal.Narrow.NativeGrid

abbrev Data := ℕ → ℕ

def size : ℕ := 194560

def x (D : Data) (i : ℕ) := D i % 2 ^ 32
def f (D : Data) (i : ℕ) := (D i >>> 32) % 2 ^ 60
def h (D : Data) (i : ℕ) := (D i >>> 92) % 2 ^ 60
def p (D : Data) (i : ℕ) := (D i >>> 152) % 2 ^ 20
def q (D : Data) (i : ℕ) := (D i >>> 172) % 2 ^ 20
def u (D : Data) (i : ℕ) := (D i >>> 192) % 2 ^ 80
def v (D : Data) (i : ℕ) := (D i >>> 272) % 2 ^ 80
def w (D : Data) (i : ℕ) := (D i >>> 352) % 2 ^ 80

def scan (D : Data) (r high : ℕ) : ℕ → ℕ → ℕ × ℕ
  | _, 0 => (0, 2 ^ 60)
  | k, n+1 =>
    if size ≤ k then (0,0) else
    if high ≤ r * x D (k+1) then (f D k, h D k) else
      let m := scan D r high (k+1) n
      (min (f D k) m.1, max (h D k) m.2)

def box (D : Data) (i k r b n : ℕ) : ℕ × ℕ :=
  if 2 * x D (i+1) ≤ b then (0,0) else
  if k ≤ size ∧ b + r * x D k ≤ 2 * x D i then
    scan D r (2 * x D (i+1) - b) k n else (0, 2 ^ 60)

def cell (D : Data) (i : ℕ) : Bool :=
  let a := box D i (p D i) 1 0 2
  let b := box D i (q D i) 3 32768 4
  let d := x D (i+1) - x D i
  decide (x D i < x D (i+1) ∧ f D i ≤ 2 * h D i ∧
    9966654 * 1500 * f D i ≤ 10000000 * (1500 * a.1 + 497 * b.1) ∧
    10000000 * (300 * a.2 + 109 * b.2) ≤ 10451048 * 300 * h D i ∧
    u D (i+1) = u D i + d * f D i ∧ v D (i+1) = v D i + d * h D i ∧
    w D (i+1) = w D i + d * (3 * f D i - 2 * h D i))

def ends (D : Data) : Bool :=
  decide (x D 0 = 0 ∧ x D size = 268435456 ∧ u D 0 = 0 ∧ v D 0 = 0 ∧ w D 0 = 0 ∧
    f D size = 0 ∧ h D size = 0 ∧ 1000 * w D size ≤ 512 * 2 ^ 76 ∧
    1000 * (2 * u D size - w D size) ≤ 489 * 2 ^ 76)

structure Verified (D : Data) : Prop where
  outer : ends D = true
  inner : ∀ i < size, cell D i = true

/-- Separate arithmetic blocks permit small independent proofs by kernel reduction. -/
def rows (D : Data) (i : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => cell D (i+n) && rows D i n

theorem rows_spec {D : Data} {i n : ℕ} (h : rows D i n = true) :
    ∀ j, i ≤ j → j < i+n → cell D j = true := by
  induction n with
  | zero => intro j h1 h2; omega
  | succ n ih =>
    rw [rows, Bool.and_eq_true] at h
    intro j h1 h2
    by_cases hj : j = i+n
    · exact hj.symm ▸ h.1
    · exact ih h.2 j h1 (by omega)

end CollatzLocal.Narrow.NativeGrid
end
