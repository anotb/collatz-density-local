module

public import Level.Clock.Narrow
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Pricing the two clocks without dropping the favorable ordinary term

Writing γ = log₂(4/3), it suffices to reserve 2r+1 in the accelerated
count. The coefficient 3-γ of D then also pays for the ordinary steps.
This retains the entire logarithmic height of the seed.
-/

@[expose] public section
namespace CollatzLocal.Gate.Fine

open CollatzLocal.Five CollatzPosDens.Level.FixedTime

def Budget (P τ : ℝ) (r : ℕ) (Δ : ℝ) : Prop :=
  2 * Δ + 1 + clockGamma * (2 * r + 1) ≤ 0.000000142 * P + τ

theorem budget {S Δ P τ : ℝ} {r : ℕ} (h : Bounds S Δ)
    (hτ : 861266919 ≤ τ) (hr : r ≤ 43991351) (hP : 0.21 * S ≤ P) :
    Budget P τ r Δ := by
  have hr' : (r : ℝ) ≤ 43991351 := by exact_mod_cast hr
  have hγr : clockGamma * (2 * r + 1) ≤ 0.416 * (2 * 43991351 + 1) :=
    mul_le_mul clockGamma_bounds.2.le (by linarith only [hr']) (by positivity) (by norm_num)
  have hs : 0 ≤ S := (by norm_num : (0 : ℝ) ≤ 2 ^ 31).trans h.start
  have he : 2 * Δ ≤ 0.000000142 * P + 800000000 := by
    rcases lt_or_ge S (2 ^ 57) with h₁ | h₁
    · have hb : 8.82 * Real.sqrt S ≤ 0.000000142 * (0.21 * S) + 655000000 := by
        linarith only [sq_nonneg (Real.sqrt S - 148000000), Real.sq_sqrt hs, hs]
      linarith only [h.early h₁, hb, hP]
    rcases lt_or_ge S (2 ^ 65) with h₂ | h₂
    · have hl : 320000000 ≤ Real.sqrt S :=
        Real.le_sqrt (by norm_num) hs |>.mpr (by linarith only [h₁])
      have hb := mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg S)
      rw [← sq, Real.sq_sqrt hs] at hb
      linarith only [h.short h₂, hP, hb, hs]
    · have hl : (2 : ℝ) ^ 32 ≤ Real.sqrt (2 ^ 65) := by
        apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
        rw [Real.sq_sqrt (by positivity)]
        norm_num
      have hb := (h.large h₂).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hl)
      linarith only [hs, hb, hP]
  unfold Budget
  linarith only [he, hγr, hτ]

private theorem clock_log_margin {n : ℕ} (hn : 1 ≤ n) :
    (1 + 0.000000142) * Real.logb 2 n ≤ clockGamma * (3.47606 * Real.log n) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnum : (1 + 0.000000142 : ℝ) ≤ 3.47606 * (clockGamma * Real.log 2) := by
    rw [clockGamma_log]
    linarith only [Real.log_two_gt_d9, Real.log_three_lt_d9]
  rw [Real.logb, ← mul_div_assoc, div_le_iff₀ (Real.log_pos (by norm_num))]
  linarith only [mul_le_mul_of_nonneg_right hnum (Real.log_nonneg hn1)]

theorem times {n t B D r k : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    (hB : (B : ℝ) ≤ Real.logb 2 ((n : ℝ) / t) + L3 * D + 1)
    (hk : (k : ℝ) ≤ Real.logb 2 t + 3 * (r : ℝ))
    (hd : Budget (Real.logb 2 ((n : ℝ) / t)) (Real.logb 2 t) r
      ((D : ℝ) - (B : ℝ) / 2)) :
    ((D + r : ℕ) : ℝ) ≤ 3.47606 * Real.log n ∧
    ((B + D + k : ℕ) : ℝ) ≤ 10.42818 * Real.log n := by
  let P := Real.logb 2 ((n : ℝ) / t)
  let τ := Real.logb 2 t
  let L := 3.47606 * Real.log n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : P + τ = Real.logb 2 n := by
    have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    have hn0 : (0 : ℝ) < n := by linarith
    unfold P τ
    rw [Real.logb_div hn0.ne' ht0.ne', sub_add_cancel]
  have h0 : 0 ≤ P + τ := by rw [hp]; exact Real.logb_nonneg (by norm_num) hn1
  have hL : (1 + 0.000000142) * (P + τ) ≤ clockGamma * L := by
    rw [hp]; exact clock_log_margin hn
  have hγ : clockGamma * (D + 2 * (r : ℝ) + 1) ≤ clockGamma * L := by
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have htau : 0 ≤ τ := Real.logb_nonneg (by norm_num) ht1
    have hbound : clockGamma * D ≤ P + 2 * ((D : ℝ) - B / 2) + 1 := by
      unfold clockGamma P
      linarith only [hB]
    change 2 * ((D : ℝ) - B / 2) + 1 + clockGamma * (2 * r + 1) ≤
      0.000000142 * P + τ at hd
    linarith only [hbound, hd, hL, htau]
  have ha := (mul_le_mul_iff_of_pos_left clockGamma_pos).mp hγ
  have hb : 2 * (L - (D : ℝ)) ≤ (3 - clockGamma) * (L - (D : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith only [clockGamma_bounds.2]) (by linarith)
  have hc : (B : ℝ) ≤ P + (2 - clockGamma) * D + 1 := by
    unfold clockGamma P
    linarith only [hB]
  change (k : ℝ) ≤ τ + 3 * r at hk
  push_cast
  change (D : ℝ) + r ≤ L ∧ _
  have he : 10.42818 * Real.log n = 3 * L := by unfold L; ring
  rw [he]
  constructor
  · linarith
  · linarith only [hL, h0, ha, hb, hc, hk, Nat.cast_nonneg (α := ℝ) r]

/-- A prefix with both iterates and the length and excess estimates
needed to append the seed. -/
def Segment (t r n : ℕ) : Prop :=
  Odd n ∧ ∃ B D : ℕ, collatz^[B + D] n = t ∧ collatzAccel^[D] n = t ∧
    (B : ℝ) ≤ Real.logb 2 ((n : ℝ) / t) + L3 * D + 1 ∧
    Budget (Real.logb 2 ((n : ℝ) / t)) (Real.logb 2 t) r ((D : ℝ) - (B : ℝ) / 2)

end CollatzLocal.Gate.Fine
end
