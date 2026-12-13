module

public import Level.Descent.Base.CurveMax
public import Level.Descent.Density.Harm

/-! A simultaneous test of the odd count on all prefixes of an octave. -/

@[expose] public section
namespace CollatzLocal.Descent.Record
open Finset CollatzPosDens.Level.FixedTime

open CollatzLocal.Rival CollatzLocal.Slide

open CollatzLocal.Curve

def Calm (x : ℕ) : Prop :=
  ∀ j ≤ Nat.log 2 x, ∀ h : ℕ, 92 * Nat.log 2 x ≤ h ^ 2 →
    2 * oddCount x j ≤ j + h ∧ j ≤ 2 * oddCount x j + h

variable {x n : ℕ} {S : Finset ℕ}

theorem large_exp : (8 : ℝ) * 10 ^ 19 ≤ Real.exp 46 := by
  have he : (2.718 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have h := pow_le_pow_left₀ (by norm_num) he 46
  rw [← Real.exp_nat_mul, mul_one] at h
  norm_num at h
  exact le_trans (by norm_num) h

theorem outlier (hn : 0 < n) (j : ℕ) (hj : j ≤ n)
    (hh : Real.sqrt (92 * (n : ℝ)) ≤ |offset x j|) :
    Stops (8 * 10 ^ 19) (Real.sqrt (92 * (n : ℝ)) / n) n x := by
  let s := Real.sqrt (92 * (n : ℝ)) / n
  have hs : 0 ≤ s := by unfold s; positivity
  have h1 : s * Real.sqrt (92 * (n : ℝ)) = 92 := by
    unfold s
    rw [div_mul_eq_mul_div, ← sq, Real.sq_sqrt (by positivity)]
    field_simp
  have h2 : (n : ℝ) * s ^ 2 = 92 := by
    unfold s
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  refine ⟨j, hj, large_exp.trans (large_pair hs ?_)⟩
  linarith only [mul_le_mul_of_nonneg_left hh hs, h1, h2,
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (sq_nonneg s)]

theorem rank_calm (hn : 0 < n)
    (h : ∀ x ∈ S, 0 < x ∧ Nat.log 2 x = n ∧ ¬ Calm x) :
    harm S ≤ 1 / (4 * 10 ^ 19) := by
  let U := S.image fun x => x - 2 ^ n
  have hu : U ⊆ range (2 ^ n) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have he := (rank_bounds (h x hx).1 (h x hx).2.1).2
    rw [pow_succ] at he
    exact mem_range.mpr (by omega)
  have hu' : U.card = S.card := by
    refine card_image_iff.mpr ?_
    intro x hx y hy he
    have := (rank_bounds (h x hx).1 (h x hx).2.1).1
    have := (rank_bounds (h y hy).1 (h y hy).2.1).1
    dsimp at he
    omega
  have hv : (U.card : ℝ) * (8 * 10 ^ 19) ≤ 2 * (2 : ℝ) ^ n := by
    apply stopped_count (by norm_num) (Real.sqrt (92 * (n : ℝ)) / n) _ _ hu
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hp,hlog,ht⟩ := h x hx
    unfold Calm at ht
    rw [hlog] at ht
    push Not at ht
    obtain ⟨j,hj,b,hb,hbad⟩ := ht
    apply outlier hn j hj
    have hsq : Real.sqrt (92 * (n : ℝ)) ≤ b := by
      rw [Real.sqrt_le_left (by positivity)]
      exact_mod_cast hb
    apply hsq.trans
    have he := count_period (x - 2 ^ n) n j hj
    rw [Nat.sub_add_cancel (rank_bounds hp hlog).1] at he
    rw [offset, ← he]
    rcases le_or_gt (2 * oddCount x j) (j + b) with hl|hl
    · have h' : (2 : ℝ) * oddCount x j + b < j := by exact_mod_cast hbad hl
      linarith only [h',neg_le_abs (2 * (oddCount x j : ℝ) - j)]
    · have h' : (j:ℝ) + b < 2 * oddCount x j := by exact_mod_cast hl
      linarith only [h',le_abs_self (2 * (oddCount x j : ℝ) - j)]
  rw [hu'] at hv
  calc
    harm S ≤ ∑ _x ∈ S, 1 / (2 : ℝ)^n := by
      refine sum_le_sum fun x hx => one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast (rank_bounds (h x hx).1 (h x hx).2.1).1
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hv]

end CollatzLocal.Descent.Record
end
