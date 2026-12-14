module

public import Level.Five.HarperData

/-!
# Integer checks for translated binary volume bounds

A single tangent is tested at both ends of each segment of the
binomial polygon. Its point of contact need not be optimal. The
choice below rounds the point where the ratio on the line is least.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open FourRoute.Harper

/-- Endpoint test for exponent s/(s + t), written without real powers. -/
def tangentPass (m s t x y z : ℕ) : Prop :=
  (s * x + t * z)^(s + t) * (2^m)^t ≤ ((s + t) * y)^(s + t) * z^t

def cubeEndpoint (m s t x y z : ℕ) : Bool :=
  decide ((s * x + t * z)^(s + t) * (2^m)^t ≤ ((s + t) * y)^(s + t) * z^t)

def cubeAim (m s t x y c d : ℕ) : ℕ :=
  let B := 2^m
  if (s + t) * (B-y) ≤ s * (B-x) ∧ (s + t) * (B-y - d) ≤ s * (B-x - c) then B
  else max x (min (x + c) ((2 * s * (c * y - d * x) + t * d) / (2 * t * d)))

def cubeAdvance (m i c : ℕ) : ℕ := c * (m - i) / (i + 1)

private theorem advance_eq (m i : ℕ) :
    cubeAdvance m i (m.choose i) = m.choose (i + 1) := by
  rw [cubeAdvance, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos i)]

def cubeBeginRow (m : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | i + 1 =>
    let p := cubeBeginRow m i
    (p.1 + p.2, cubeAdvance m i p.2)

private theorem beginRow_spec (m i : ℕ) :
    cubeBeginRow m i = (ball m i, m.choose i) := by
  induction i with
  | zero => simp [cubeBeginRow]
  | succ i ih => simp only [cubeBeginRow, ih, advance_eq, ball_next]

def cubeSegments (m r s t : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => true
  | k + 1, i, x, c, y, d =>
    let z := cubeAim m s t x y c d
    decide (0 < z) && cubeEndpoint m s t x y z && cubeEndpoint m s t (x + c) (y + d) z &&
      cubeSegments m r s t k (i + 1) (x + c) (cubeAdvance m i c) (y + d) (cubeAdvance m (i + r) d)

/-- The two binomial rows start at indices 1 and r + 1. -/
def cubeCheck (m r s t : ℕ) : Bool :=
  let p := cubeBeginRow m (1 + r)
  decide (0 < m ∧ 0 < s ∧ 0 < t) &&
    cubeSegments m r s t m 1 1 m p.1 p.2

private theorem segments_spec (m r s t k i : ℕ)
    (h : cubeSegments m r s t k i (ball m i) (m.choose i)
        (ball m (i + r)) (m.choose (i + r)) = true)
    (j : ℕ) (lo : i ≤ j) (hi : j < i + k) :
    ∃ z : ℕ, 0 < z ∧ tangentPass m s t (ball m j) (ball m (j + r)) z ∧
      tangentPass m s t (ball m (j + 1)) (ball m (j + 1 + r)) z := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [cubeSegments] at h
    simp only [Bool.and_eq_true, cubeEndpoint, decide_eq_true_eq, advance_eq, ← ball_next,
      show i + r + 1 = i + 1 + r by omega] at h
    rcases lo.eq_or_lt with rfl | hlt
    · exact ⟨_, h.1.1.1, h.1.1.2, h.1.2⟩
    · exact ih (i + 1) h.2 (by omega) (by omega)

theorem cubeCheck_spec {m r s t : ℕ} (h : cubeCheck m r s t = true) :
    0 < m ∧ 0 < s ∧ 0 < t ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ m →
    ∃ z : ℕ, 0 < z ∧ tangentPass m s t (ball m j) (ball m (j + r)) z ∧
      tangentPass m s t (ball m (j + 1)) (ball m (j + 1 + r)) z := by
  simp only [cubeCheck, beginRow_spec, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1, h.1.2.1, h.1.2.2, fun j hlo hhi => ?_⟩
  apply segments_spec m r s t m 1 _ j hlo (by omega)
  rw [ball_one, Nat.choose_one_right]
  exact h.2

end CollatzLocal.Narrow
end
