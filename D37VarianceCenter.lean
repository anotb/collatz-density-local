module

public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A four-point comparison with only two nontrivial tests of the endpoint ratio.
The two interior weights are bounded below using log concavity. -/

@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Variance
open Real Finset
set_option maxHeartbeats 1200000

def span (d : ℝ) := 1.414 + 0.66*d
def inside (d : ℝ) := 1.414 - 0.34*d
def center (k d : ℝ) := 0.707 + k*d
def test (k d u v : ℝ) :=
  u*((center k d)^2 - 0.707^2) + ((span d - center k d)^2 - 0.707^2)
    + 2*v*((inside d - center k d)^2 - 0.707^2)

theorem span_pos {d : ℝ} (hd : 0 ≤ d) : 0 < span d := by unfold span; positivity

private theorem logarithm {l u : ℝ} (hl : l < 256)
    (h : (256/(256-l))^256 ≤ u) : l ≤ log u := by
  have ht := sub_pos.mpr hl
  have hv : 0 < 256/(256-l) := by positivity
  have h₁ := Real.log_le_log (pow_pos hv _) h
  rw [Real.log_pow, Nat.cast_ofNat] at h₁
  apply le_trans _ h₁
  have h₂ := Real.one_sub_inv_le_log_of_pos hv
  rw [inv_div] at h₂
  linarith only [h₂]

private theorem exponential {d l g u : ℝ}
    (hd : 0 ≤ d) (hD : d ≤ 0.661)
    (hu : 0 < u) (hl : 0 ≤ l) (h : l ≤ log u)
    (bound : ∀ x : ℝ, 0 ≤ x → x ≤ 0.358 →
      1.414*g ≤ (1-0.66*x)*l*(1+l*x/2+(l*x)^2/6)) :
    1+g*d ≤ u^(d/span d) := by
  let x := d/span d
  have hs := span_pos hd
  have hx : 0 ≤ x := div_nonneg hd hs.le
  have hx' : x ≤ 0.358 := (div_le_iff₀ hs).mpr (by unfold span; linarith)
  have hh : x * span d = d := div_mul_cancel₀ _ hs.ne'
  have he : (1 - 0.66*x)*span d = 1.414 := by
    unfold span at hh ⊢
    linarith only [hh]
  have hh' := mul_le_mul_of_nonneg_left (bound x hx hx') hs.le
  have hh'' : 1.414*g*span d ≤ 1.414*l*(1+l*x/2+(l*x)^2/6) := by
    linarith only [hh', congrArg (· * (l*(1+l*x/2+(l*x)^2/6))) he]
  have ha := mul_le_mul_of_nonneg_left hh'' hx
  have hb : 1+g*d ≤ 1+l*x+(l*x)^2/2+(l*x)^3/6 := by
    linarith only [ha, congrArg (g * ·) hh]
  rw [Real.rpow_def_of_pos hu]
  apply hb.trans
  apply le_trans _ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hx))
  have h₀ := Real.sum_le_exp_of_nonneg (mul_nonneg hl hx) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h₀
  linarith only [h₀]

private theorem endpoint₁ {d : ℝ} (hd : 0 ≤ d) (hD : d ≤ 0.661) :
    1+0.624*d ≤ (2.65:ℝ)^(d/span d) := by
  apply exponential (l := 0.970) hd hD (by norm_num) (by norm_num)
    (logarithm (by norm_num) (by norm_num))
  intro x hx hx'
  linarith only [hx, hx', mul_nonneg hx (sub_nonneg.mpr hx'),
    mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx')]

private theorem endpoint₂ {d : ℝ} (hd : 0 ≤ d) (hD : d ≤ 0.661) :
    1+0.773*d ≤ (3.2:ℝ)^(d/span d) := by
  apply exponential (l := 1.159) hd hD (by norm_num) (by norm_num)
    (logarithm (by norm_num) (by norm_num))
  intro x hx hx'
  linarith only [hx, hx', mul_nonneg hx (sub_nonneg.mpr hx'),
    mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx')]

private theorem middle_sign {d k : ℝ} (hd : 0 ≤ d) (hD : d ≤ 0.661)
    (hk : 0 ≤ k) (hk' : k ≤ 0.33) :
    (inside d - center k d)^2 - 0.707^2 ≤ 0 := by
  have h₁ : 0 ≤ inside d - center k d := by
    unfold inside center
    linarith only [hD,mul_le_mul_of_nonneg_right hk' hd]
  have h₂ : inside d - center k d ≤ 0.707 := by
    unfold inside center
    linarith only [hd,mul_nonneg hk hd]
  exact sub_nonpos.mpr (pow_le_pow_left₀ h₁ h₂ 2)

private theorem combine {d k u x y v w : ℝ}
    (hd : 0 ≤ d) (hD : d ≤ 0.661) (hk : 0 ≤ k) (hk' : k ≤ 0.33)
    (hx : 0 ≤ x) (hxy : x < y) (hu : x ≤ u) (hu' : u ≤ y)
    (hv : v ≤ x^(d/span d)) (hw : w ≤ y^(d/span d))
    (h₁ : test k d x v ≤ 0) (h₂ : test k d y w ≤ 0) :
    test k d u (u^(d/span d)) ≤ 0 := by
  have hs := span_pos hd
  have hp := div_nonneg hd hs.le
  have hq : d/span d ≤ 1 := (div_le_one hs).mpr (by unfold span; linarith)
  have ht := sub_pos.mpr hxy
  let a := (y-u)/(y-x)
  let b := (u-x)/(y-x)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hu') ht.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hu) ht.le
  have hab : a+b = 1 := by unfold a b; field_simp; ring
  have hmix : a*x+b*y = u := by unfold a b; field_simp; ring
  have hc := (Real.concaveOn_rpow hp hq).2 (Set.mem_Ici.mpr hx)
    (Set.mem_Ici.mpr (hx.trans hxy.le)) ha hb hab
  simp only [smul_eq_mul, hmix] at hc
  have h₃ := (add_le_add (mul_le_mul_of_nonneg_left hv ha)
    (mul_le_mul_of_nonneg_left hw hb)).trans hc
  have h₄ := mul_le_mul_of_nonpos_right h₃ (middle_sign hd hD hk hk')
  unfold test at *
  linarith only [h₄,mul_nonpos_of_nonneg_of_nonpos ha h₁,
    mul_nonpos_of_nonneg_of_nonpos hb h₂,
    congrArg (· * ((span d - center k d)^2 - 0.707^2)) hab,
    congrArg (· * ((center k d)^2 - 0.707^2)) hmix]

theorem center_exists {d u : ℝ} (hd : 0 ≤ d) (hD : d ≤ 0.661) (hu : 1 ≤ u) :
    ∃ k : ℝ, 0 ≤ k ∧ k ≤ 0.33 ∧ test k d u (u^(d/span d)) ≤ 0 := by
  have h₁ := mul_nonneg hd (sub_nonneg.mpr hD)
  have h₂ := mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hD)
  have h₃ := sq_nonneg d
  rcases le_or_gt u 2.65 with h | h
  · refine ⟨0.19, by norm_num, by norm_num,
      combine hd hD (by norm_num) (by norm_num) (by norm_num) (by norm_num) hu h
        (v := 1) (by simp) (endpoint₁ hd hD) ?_ ?_⟩
    all_goals
      unfold test span inside center
      linarith only [hd,h₁,h₂,h₃]
  rcases le_or_gt u 3.2 with h' | h'
  · refine ⟨0.095, by norm_num, by norm_num,
      combine hd hD (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.le h'
        (endpoint₁ hd hD) (endpoint₂ hd hD) ?_ ?_⟩
    all_goals
      unfold test span inside center
      linarith only [hd,h₁,h₂,h₃]
  refine ⟨0, le_rfl, by norm_num, ?_⟩
  have h₄ := (endpoint₂ hd hD).trans
    (Real.rpow_le_rpow (by norm_num) h'.le (div_nonneg hd (span_pos hd).le))
  have h₅ := mul_le_mul_of_nonpos_right h₄ (middle_sign hd hD (k:=0) le_rfl (by norm_num))
  unfold test span inside center at *
  linarith only [hd,h₁,h₂,h₃,h₅]

#print axioms center_exists

end CollatzLocal.Narrow.DensityRoute.Port.Variance
end
end
