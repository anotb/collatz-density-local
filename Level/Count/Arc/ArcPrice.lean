module

public import Level.Count.Arc.ArcTransfer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Weighted row tests for the 0.046 radian arc

The row price uses a shift of four trits. Above the target count the
extension factor `2 / z - 1` stays within the same budget for at most
120 further bits.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset CollatzPosDens Five.Residual
noncomputable section

variable {s : ℕ} {z : ℂ}

theorem after_le (hz : ‖z‖ = 1) : ‖after z‖ ≤ 1 + ‖z - 1‖ ^ 2 := by
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have he : after z = (2 - z) / z := by rw [after, sub_div, div_self hn]
  rw [he, norm_div, hz, div_one]
  have hu : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  have hs : ‖(2 : ℂ) - z‖ ^ 2 = 1 + 2 * ‖z - 1‖ ^ 2 := by
    rw [show (2 : ℂ) = 1+1 by norm_num]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.add_re, Complex.add_im]
    nlinarith only [hu]
  nlinarith only [hs, sq_nonneg (‖z - 1‖ ^ 2), sq_nonneg ‖z - 1‖, norm_nonneg ((2 : ℂ) - z)]

theorem after_arc {x ρ : ℝ} (hx : |x| ≤ ρ) :
    ‖after (Complex.exp (Complex.I * x))‖ ≤ 1 + ρ ^ 2 := by
  refine (after_le (Complex.norm_exp_I_mul_ofReal x)).trans (add_le_add le_rfl ?_)
  exact pow_le_pow_left₀ (norm_nonneg _) (Real.norm_exp_I_mul_ofReal_sub_one_le.trans
    (by simpa only [Real.norm_eq_abs] using hx)) _

theorem arcTest_of_cost {C : ℕ → ℝ} {B : ℝ} {x : ResidueGroup s}
    {a : ℕ → ℕ → ℂ} {n : ℕ} {W : ℕ → ℝ}
    (ha : a 0 0 = 1) (hc : 0 < C s)
    (hw : ∀ j ≤ n, arcPrice C B s j ≤ W j * C s)
    (h : arcCost x a n W < 1) : ArcTest C B x := by
  refine ⟨n, a, ha, lt_of_le_of_lt ?_ (mul_lt_of_lt_one_left hc h)⟩
  have hs (v : ℂ) (j : ℕ) (hj : j ≤ n) : ‖v‖ * arcPrice C B s j ≤ ‖v‖ * W j * C s :=
    (mul_le_mul_of_nonneg_left (hw j hj) (norm_nonneg _)).trans_eq (mul_assoc ..).symm
  rw [arcCost, arcCost, add_mul, sum_mul, sum_mul]
  apply add_le_add
  · exact sum_le_sum fun j hj => hs _ _ (mem_range_succ_iff.mp hj)
  refine sum_le_sum fun t ht => ?_
  rw [sum_mul]
  exact sum_le_sum fun j hj =>
    hs _ _ ((mem_range_succ_iff.mp hj).trans (mem_range.mp ht))

def localSeed : ℕ → ℕ
  | 0 => 1000 | 1 => 1732 | 2 => 2646 | 3 => 3964 | 4 => 5649 | 5 => 7735
  | 6 => 10405 | 7 => 13180 | 8 => 16422 | 9 => 20821 | 10 => 26124
  | 11 => 31304 | 12 => 37795 | 13 => 45346 | 14 => 52279 | 15 => 61400
  | _ => 69390

def localWeight (d : ℕ) : ℝ :=
  localSeed d / (1000 : ℝ) * 1.075 ^ (min d 85 - 16) * 1.030 ^ (d - 85)

theorem localWeight_pos (d : ℕ) : 0 < localWeight d := by
  have hs : 0 < localSeed d := by unfold localSeed; split <;> decide
  unfold localWeight
  positivity

def shortBound (d : ℕ) : ℝ := 5.65 / localWeight (min 180 (d+4))

theorem shortBound_pos (d : ℕ) : 0 < shortBound d :=
  div_pos (by norm_num) (localWeight_pos _)

def shortRatio (s j : ℕ) : ℝ := localWeight (s+4) / localWeight (s+4-j)

private theorem past_price {j : ℕ} (hj : s ≤ j) (ht : j ≤ s + 120) :
    (1.00256 : ℝ) ^ (j-s) ≤ 5.65 / localWeight (s+4-j) := by
  rcases lt_or_ge j (s+4) with h | h
  · have hh : j = s ∨ j = s+1 ∨ j = s+2 ∨ j = s+3 := by omega
    rcases hh with rfl | rfl | rfl | rfl <;>
      simp only [Nat.add_sub_add_left, Nat.add_sub_cancel_left, Nat.sub_self] <;>
      norm_num [localWeight, localSeed]
  rw [Nat.sub_eq_zero_of_le h]
  refine (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 1.00256)
    (by omega : j-s ≤ 120)).trans ?_
  norm_num [localWeight, localSeed]

theorem short_price (hs : s ≤ 176) {j : ℕ} (ht : j ≤ s + 120) :
    arcPrice shortBound 1.00256 s j ≤ shortRatio s j * shortBound s := by
  have he : shortRatio s j * shortBound s = 5.65 / localWeight (s+4-j) := by
    rw [shortRatio, shortBound, min_eq_right (by omega : s+4 ≤ 180)]
    have hp := localWeight_pos (s+4)
    have hq := localWeight_pos (s+4-j)
    field_simp
  rw [he, arcPrice]
  split
  · rw [shortBound, min_eq_right (by omega : s-j+4 ≤ 180), show s-j+4 = s+4-j by omega]
  · exact past_price (by omega) ht

theorem short_test {x : ResidueGroup s} {a : ℕ → ℕ → ℂ} {n : ℕ}
    (hs : s ≤ 176) (ht : n ≤ s + 120) (ha : a 0 0 = 1)
    (h : arcCost x a n (shortRatio s) < 1) : ArcTest shortBound 1.00256 x :=
  arcTest_of_cost ha (shortBound_pos _) (fun _ hj => short_price hs (hj.trans ht)) h

end
end CollatzLocal.Narrow
end
