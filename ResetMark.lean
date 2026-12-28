module

public import ResetWait
public import Level.Five.GateNarrowErrorClock
public import Level.Five.GateNarrowForecastPowerGrid
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Fourier cost of a clock with a long independent continuation

Test the residual character of conductor s. In a central interval for
the time of the first s ones, subtract the value of the clock test at
the mean time. Only the variation across this interval needs the marked
Fourier estimate. Outside the interval pay the fair tail once.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Smooth

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Five.Marked

variable {s R h : ℕ} {x : ResidueGroup s}

def inside (s R n : ℕ) : Prop := 2 * s - R < n ∧ n ≤ 2 * s + R

instance (s R n : ℕ) : Decidable (inside s R n) := by unfold inside; infer_instance

noncomputable def keptMark (s R n : ℕ) : ℝ := if inside s R n then 1 else 0

theorem kept_test (s R : ℕ) : ForecastTest (keptMark s R) := by
  intro n
  rw [keptMark]
  split <;> norm_num

private theorem small_exp {x : ℝ} (h : x ≤ -40) : Real.exp x ≤ 1 / (2 * 10 ^ 16) := by
  refine (Real.exp_le_exp.mpr h).trans ?_
  rw [Real.exp_neg, show (40 : ℝ) = ↑(40 : ℕ) * (1 : ℝ) by norm_num,
    Real.exp_nat_mul, ← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    ((by norm_num : (2 : ℝ) * 10 ^ 16 ≤ 2.7 ^ 40).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) 40))

theorem outside (hs : R < 2*s) (hp : 0 < R) (hr : 40 * (4*s + 2*R) ≤ (R - 1) ^ 2) :
    1 - waitAvg s (keptMark s R) 0 ≤ 1 / 10 ^ 16 := by
  have hr' : 40 * (4*(s : ℝ) + 2*R) ≤ (↑(R - 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hr
  rw [Nat.cast_sub hp, Nat.cast_one] at hr'
  have hx : 0 ≤ ((R : ℝ) - 1) / 2 := by
    have : (1 : ℝ) ≤ R := by exact_mod_cast hp
    linarith
  have h₁ := waitAvg_interval (t := 0) (L := 2*s-R) (R := 2*s+R) (kept_test s R) s
    (fun i hl hu => by rw [Nat.zero_add, keptMark, ite_eq_left (show inside s R i from ⟨hl,hu⟩)])
  have hlt : (0 : ℝ) < (↑(2*s-R : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgt : (0 : ℝ) < (↑(2*s+R : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h₂ := (waitAvg_too_early (n := s) (L := 2*s-R) (by omega) hx
    (by rw [Nat.cast_sub hs.le]; push_cast; linarith)).trans
    (small_exp (by
      rw [div_le_iff₀ hlt, Nat.cast_sub hs.le]
      push_cast
      linarith only [hr',Nat.cast_nonneg (α := ℝ) R]))
  have h₃ := (waitAvg_too_late (n := s) (L := 2*s+R) (by omega) hx
    (by push_cast; linarith)).trans
    (small_exp (by rw [div_le_iff₀ hgt]; push_cast; linarith only [hr']))
  linarith only [h₁,h₂,h₃]

private theorem tail_bound {e : ℕ → ℂ} (he : ∀ n, ‖e n‖ ≤ 1 - keptMark s R n)
    (x : ResidueGroup s) :
    ‖dft s x e‖ ≤ 1 - waitAvg s (keptMark s R) 0 := by
  have hb : Bounded e := fun n => (he n).trans (sub_le_self _ ((kept_test s R) n).1)
  have h₀ := geometric_total s
  have h₁ := (kept_test s R).summable s 0
  have h₂ := hb.summable_norm s s x
  refine (norm_tsum_le_tsum_norm h₂).trans ?_
  rw [← h₀.tsum_eq, waitAvg, ← h₀.summable.tsum_sub h₁]
  refine h₂.tsum_le_tsum (fun w => ?_) (h₀.summable.sub h₁)
  rw [term, norm_mul, norm_mul, AddChar.norm_apply, mul_one, norm_inv, norm_pow, Complex.norm_ofNat]
  simpa only [Nat.zero_add, mul_sub, mul_one] using
    mul_le_mul_of_nonneg_left (he w.val.valSum) (by positivity : 0 ≤ ((2 : ℝ) ^ w.val.valSum)⁻¹)

private theorem decompose {F : ℕ → ℝ} {δ : ℝ} (hf : ForecastTest F) (hd : 0 < δ)
    (hv : ∀ n, inside s R n → |F n - F (2*s)| ≤ δ)
    (hx : IsUnit x) {B : ℝ} (hb : Bound s B) :
    ‖dft s x (fun n => (F n : ℂ))‖ ≤ ‖refLawDft s x‖ + δ * B + (1 - waitAvg s (keptMark s R) 0) := by
  let a := F (2*s)
  let g : ℕ → ℂ := fun n => if inside s R n then ↑((F n - a)/δ) else 0
  let e : ℕ → ℂ := fun n => if inside s R n then 0 else ↑(F n - a)
  have hg : Bounded g := by
    intro n
    unfold g
    split
    · rename_i h
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hd, div_le_iff₀ hd, one_mul]
      exact hv n h
    simp
  have he (n : ℕ) : ‖e n‖ ≤ 1 - keptMark s R n := by
    unfold e keptMark
    split
    · simp
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le, sub_zero]
    unfold a
    constructor <;> linarith only [(hf n).1, (hf n).2, (hf (2*s)).1, (hf (2*s)).2]
  have he' : Bounded e := fun n => (he n).trans (sub_le_self _ ((kept_test s R) n).1)
  have ho : Bounded (fun _ => 1) := fun _ => by simp
  have eq : dft s x (fun n => (F n : ℂ)) =
      (a : ℂ) * refLawDft s x + (δ : ℂ) * dft s x g + dft s x e := by
    rw [← dft_one]
    unfold dft core
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← ((ho.summable_norm s s x).of_norm.mul_left (a : ℂ)).tsum_add
        ((hg.summable_norm s s x).of_norm.mul_left (δ : ℂ)),
      ← (((ho.summable_norm s s x).of_norm.mul_left (a : ℂ)).add
        ((hg.summable_norm s s x).of_norm.mul_left (δ : ℂ))).tsum_add
          (he'.summable_norm s s x).of_norm]
    refine tsum_congr fun w => ?_
    simp only [term,g,e]
    split
    · have hd' : (δ : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      push_cast
      field_simp
      ring
    push_cast
    ring
  rw [eq]
  refine (norm_add_le _ _).trans (add_le_add ?_ (tail_bound he _))
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hd, abs_of_nonneg (hf (2*s)).1]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hf (2*s)).2)
    (mul_le_mul_of_nonneg_left (hb x hx g hg) hd.le)

noncomputable def price (R : ℕ) : ℝ := 1.63 + 317 * R / 53000

theorem smooth_transform (hp : ForecastPower.Primitive) (hs : 1158 ≤ s) (hu : s ≤ 500000)
    (hr : 0 < R) (hr' : R < 2*s) (hc : 40*(4*s+2*R) ≤ (R-1)^2)
    (hh : 234100000 ≤ h) (K S : ℕ) (hx : IsUnit x) :
    ‖dft s x (fun n => (waitAvg h (clockWindow K) (S+n) : ℂ))‖ ^ 2 ≤
      price R ^ 2 / (s : ℝ) ^ 5 := by
  let F n := waitAvg h (clockWindow K) (S+n)
  have hf : ForecastTest F := fun n => (clockWindow_test K).avg h _
  have hv (n : ℕ) (hn : inside s R n) : |F n - F (2*s)| ≤ (R : ℝ) / 53000 := by
    unfold inside at hn
    exact window_dist hh _ (by omega) (by omega)
  let d := √((s : ℝ)^5)
  have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hd : 0 < d := by unfold d; positivity
  have he : d ^ 2 = (s : ℝ)^5 := Real.sq_sqrt (by positivity)
  have hb : Bound s (317 / d) := by
    intro y hy f hf
    apply le_of_sq_le_sq _ (by positivity)
    refine (Marked.power_bound_sq hs hy hf).trans ?_
    rw [div_pow, div_pow, he, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have ha : ‖refLawDft s x‖ ≤ 1.6 / d := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow, he]
    exact (hp s (by omega) x hx).trans
      (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have hδ : 0 < (R : ℝ) / 53000 := by positivity
  have hm := decompose hf hδ hv hx hb
  have hcost : 1 / (10 : ℝ)^16 ≤ 0.03 / d := by
    have hd' : d ≤ 300000000000000 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [he]
      exact (pow_le_pow_left₀ hs'.le
        (by exact_mod_cast hu : (s : ℝ) ≤ 500000) 5).trans (by norm_num)
    rw [div_le_div_iff₀ (by norm_num) hd]
    linarith only [hd']
  have hbound := hm.trans (add_le_add
    (add_le_add ha le_rfl) ((outside hr' hr hc).trans hcost))
  refine (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans_eq ?_
  rw [← he, ← div_pow]
  congr 1
  unfold price
  ring

#print axioms outside
#print axioms smooth_transform

end CollatzLocal.Narrow.Fourth.Smooth
end

