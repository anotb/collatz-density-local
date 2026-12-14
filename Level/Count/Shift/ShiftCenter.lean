module

public import Level.Count.Selection.ProfileCDF
public import Level.Count.Shift.ShiftScale
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Four Gaussian weights after normalization

Place the heavier endpoint at 0 and the lighter one at 1+s. The other
two locations lie in the interval [1.515s, 1−.515s]. Log concavity
bounds their weights relative to the endpoint weights. A common center
then controls the second moment of all four locations.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Gauss

noncomputable section
open Finset

def BalancedCenters : Prop :=
  ∀ s u : ℝ, 0 ≤ s → s ≤ 309 / 1000 → 1 ≤ u →
    ∃ h : ℝ, 0 ≤ h ∧ h ≤ 1 / 2 ∧
      u * ((1 / 2 + h * s) ^ 2 - 1 / 4) +
        2 * u ^ ((1515 / 1000 : ℝ) * s / (1 + s)) *
          ((1 / 2 - (515 / 1000 + h) * s) ^ 2 - 1 / 4) +
        ((1 / 2 + (1 - h) * s) ^ 2 - 1 / 4) ≤ 0

private theorem log_density (x : ℝ) :
    Real.log (pdf x) = Real.log (pdf 0) - x ^ 2 / 2 := by
  have hp : pdf x = pdf 0 * Real.exp (-(x ^ 2) / 2) := by simp [pdf_eq]
  rw [hp, Real.log_mul (pdf_pos 0).ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

private theorem interp_density {a b p r : ℝ} (hw : pdf b ≤ pdf a)
    (hp : p ≤ r) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    pdf b * (pdf a / pdf b) ^ p ≤ pdf (r * a + (1 - r) * b) := by
  have ha := pdf_pos a
  have hb := pdf_pos b
  have hd := div_pos ha hb
  have hc := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr (Real.log_le_log hb hw))
  rw [← Real.log_le_log_iff (mul_pos hb (Real.rpow_pos_of_pos hd _)) (pdf_pos _),
    Real.log_mul hb.ne' (Real.rpow_pos_of_pos hd _).ne', Real.log_rpow hd,
    Real.log_div ha.ne' hb.ne']
  rw [log_density a, log_density b] at hc
  rw [log_density a, log_density b, log_density (r * a + (1 - r) * b)]
  linarith only [hc, mul_nonneg (mul_nonneg hr (sub_nonneg.mpr hr')) (sq_nonneg (a - b))]

private theorem middle_density {s k a b t : ℝ} (hs : 0 ≤ s) (hw : pdf b ≤ pdf a)
    (he : 1 + s = k * (b - a))
    (hl : 1515 / 1000 * s ≤ k * (t - a)) (hu : k * (t - a) ≤ 1 - 515 / 1000 * s) :
    pdf b * (pdf a / pdf b) ^ ((1515 / 1000 : ℝ) * s / (1 + s)) ≤ pdf t := by
  let r := 1 - k * (t - a) / (1 + s)
  have hpos : 0 < 1 + s := by positivity
  have hp : 1515 / 1000 * s / (1 + s) ≤ r := by
    unfold r
    field_simp
    linarith only [hu]
  have hr : r ≤ 1 := sub_le_self _ (div_nonneg (le_trans (by positivity) hl) hpos.le)
  have hrel : t = r * a + (1 - r) * b := by
    unfold r
    field_simp
    linear_combination (t - a) * he
  rw [hrel]
  exact interp_density hw hp ((by positivity : 0 ≤ 1515 / 1000 * s / (1 + s)).trans hp) hr

private theorem middle_charge {s h v w y : ℝ} (hs : 0 ≤ s)
    (hh : 0 ≤ h) (hh' : h ≤ 1 / 2)
    (hl : 1515 / 1000 * s ≤ v) (hu : v ≤ 1 - 515 / 1000 * s)
    (hw : 0 ≤ w) (hy : y ≤ w) :
    w * ((v - (1 / 2 + h * s)) ^ 2 - 1 / 4) ≤
      y * ((1 / 2 - (515 / 1000 + h) * s) ^ 2 - 1 / 4) := by
  let D := 1 / 2 - (515 / 1000 + h) * s
  let T := v - (1 / 2 + h * s)
  have h₁ : 0 ≤ D - T := by unfold D T; linarith only [hu]
  have h₂ : 0 ≤ D + T := by
    unfold D T
    linarith only [hl, mul_le_mul_of_nonneg_right hh' hs]
  have h₃ : 0 ≤ D := by linarith only [h₁, h₂]
  have h₄ : D ≤ 1 / 2 := sub_le_self _ (by positivity)
  have ht : T ^ 2 - 1 / 4 ≤ D ^ 2 - 1 / 4 := by linarith only [mul_nonneg h₁ h₂]
  have hd : D ^ 2 - 1 / 4 ≤ 0 := by linarith only [pow_le_pow_left₀ h₃ h₄ 2]
  exact (mul_le_mul_of_nonneg_left ht hw).trans (mul_le_mul_of_nonpos_right hy hd)

theorem centered_four (hc : BalancedCenters) (z : ℕ → ℝ) (x : ℝ)
    {i j : ℕ} (hi : i ∈ range 4) (hj : j ∈ range 4) (hne : i ≠ j)
    {s k : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 309 / 1000)
    (hw : pdf (x + z j) ≤ pdf (x + z i)) (he : 1 + s = k * (z j - z i))
    (hm : ∀ q ∈ range 4, q ≠ i → q ≠ j →
      1515 / 1000 * s ≤ k * (z q - z i) ∧ k * (z q - z i) ≤ 1 - 515 / 1000 * s) :
    ∃ c : ℝ, (∑ q ∈ range 4,
      pdf (x + z q) * ((k * (z q - z i) - c) ^ 2 - 1 / 4)) ≤ 0 := by
  let u := pdf (x + z i) / pdf (x + z j)
  obtain ⟨h, hh, hh', hp⟩ := hc s u hs hs' ((one_le_div (pdf_pos _)).mpr hw)
  let A (q : ℕ) := pdf (x + z q) * ((k * (z q - z i) - (1 / 2 + h * s)) ^ 2 - 1 / 4)
  let B := pdf (x + z j) * u ^ ((1515 / 1000 : ℝ) * s / (1 + s)) *
    ((1 / 2 - (515 / 1000 + h) * s) ^ 2 - 1 / 4)
  let S := ((range 4).erase i).erase j
  have hj' : j ∈ (range 4).erase i := mem_erase.mpr ⟨hne.symm, hj⟩
  have hcard : S.card = 2 := by
    unfold S
    rw [card_erase_of_mem hj', card_erase_of_mem hi, card_range]
  have ht : ∑ q ∈ S, A q ≤ ∑ _q ∈ S, B := by
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hqj, hqi'⟩ := mem_erase.mp hq
    obtain ⟨hqi,hq'⟩ := mem_erase.mp hqi'
    obtain ⟨hl,hu⟩ := hm q hq' hqi hqj
    have hqW : pdf (x + z j) * u ^ ((1515 / 1000 : ℝ) * s / (1 + s)) ≤ pdf (x + z q) := by
      refine middle_density (k := k) hs hw ?_ ?_ ?_
      · rwa [add_sub_add_left_eq_sub]
      · rwa [add_sub_add_left_eq_sub]
      · rwa [add_sub_add_left_eq_sub]
    exact middle_charge hs hh hh' hl hu (pdf_pos _).le hqW
  rw [sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat] at ht
  have hai : A i = pdf (x + z j) * u * ((1 / 2 + h * s) ^ 2 - 1 / 4) := by
    unfold u
    rw [mul_div_cancel₀ _ (pdf_pos _).ne']
    unfold A
    ring
  have haj : A j = pdf (x + z j) * ((1 / 2 + (1 - h) * s) ^ 2 - 1 / 4) := by
    unfold A
    rw [← he]
    ring
  refine ⟨1 / 2 + h * s, ?_⟩
  change (∑ q ∈ range 4, A q) ≤ 0
  rw [← sum_erase_add _ _ hi, ← sum_erase_add _ _ hj', hai, haj]
  change (∑ q ∈ S, A q) + _ + _ ≤ 0
  unfold B at ht
  linarith only [ht, mul_le_mul_of_nonneg_left hp (pdf_pos (x + z j)).le]

/-- A gap above the elementary range bound must use the sole expensive
edge leaving its upper endpoint and entering its lower endpoint. -/
private theorem middle_range {d e : ℕ} (hd : d ≤ 661)
    {z : ℕ → ℝ} {D : ℝ} (hD : 0 < D)
    (hz : ∀ i ∈ range 4, ∀ j ∈ range 4, z i - z j ≤ cost 2 d e i j / D)
    {l r : ℕ} (hl : l ∈ range 4) (hr : r ∈ range 4) (hne : l ≠ r)
    (hw : Real.sqrt 2 < D * (z r - z l)) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 309 / 1000 ∧
      1 + s = D / Real.sqrt 2 * (z r - z l) ∧
      ∀ q ∈ range 4, q ≠ l → q ≠ r →
        1515 / 1000 * s ≤ D / Real.sqrt 2 * (z q - z l) ∧
        D / Real.sqrt 2 * (z q - z l) ≤ 1 - 515 / 1000 * s := by
  obtain ⟨_, hab, hb, hc⟩ := cost_limits hd
  have hrt : (1414 : ℝ) / 1000 ≤ Real.sqrt 2 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hlow (i j : ℕ) (hij : i ≠ j) (hmod : j ≠ (i + e) % 4) :
      cost 2 d e i j = (costLo d : ℝ) / 1000 := by simp [cost, hij, hmod]
  have hcost := (le_div_iff₀ hD).mp (hz r hr l hl)
  have hmod : l = (r + e) % 4 := by
    by_contra h
    rw [hlow r l hne.symm h] at hcost
    linarith only [hw, hcost, hab, hc]
  have hexp : cost 2 d e r l = (costHi d : ℝ) / 1000 := by
    simp only [cost, ite_eq_right hne.symm, ite_eq_right (by decide : (2 : ℕ) ≠ 1),
      ite_eq_left hmod]
  rw [hexp] at hcost
  let k := D / Real.sqrt 2
  let s := k * (z r - z l) - 1
  have hs : 0 ≤ s := by
    unfold s k
    field_simp
    linarith only [hw]
  have hs' : s ≤ 309 / 1000 := by
    unfold s k
    field_simp
    linarith only [hrt, hb, hcost]
  have he : 1 + s = k * (z r - z l) := by unfold s; ring
  have ht (x : ℝ) (hx : x ≤ (costLo d : ℝ) / 1000 / D) :
      k * x ≤ 1 - 515 / 1000 * s := by
    rw [le_div_iff₀ hD] at hx
    unfold s k
    field_simp
    linarith only [hx, hc, hcost]
  refine ⟨s, hs, hs', he, ?_⟩
  intro q hq hql hqr
  have hq₁ : q ≠ (r + e) % 4 := by rwa [← hmod]
  have hq₂ : l ≠ (q + e) % 4 := by
    have hq' := mem_range.mp hq
    have hr' := mem_range.mp hr
    omega
  have ha := hz r hr q hq
  have hb' := hz q hq l hl
  rw [hlow _ _ hqr.symm hq₁] at ha
  rw [hlow _ _ hql hq₂] at hb'
  refine ⟨?_, ht _ hb'⟩
  change 1515 / 1000 * s ≤ k * (z q - z l)
  linarith only [he, ht _ ha]

/-- Orient the normalized coordinates toward the lighter endpoint. -/
theorem wide_four_center (hc : BalancedCenters) {d e : ℕ} (hd : d ≤ 661)
    {z : ℕ → ℝ} {D : ℝ} (hD : 0 < D)
    (hz : ∀ i ∈ range 4, ∀ j ∈ range 4, z i - z j ≤ cost 2 d e i j / D)
    {l r : ℕ} (hl : l ∈ range 4) (hr : r ∈ range 4)
    (hw : Real.sqrt 2 < D * (z r - z l)) (x : ℝ) :
    ∃ k t : ℝ, k ^ 2 = D ^ 2 / 2 ∧
      (∑ q ∈ range 4, pdf (x + z q) * ((k * z q - t) ^ 2 - 1 / 4)) ≤ 0 := by
  have hne : l ≠ r := by
    rintro rfl
    rw [sub_self, mul_zero] at hw
    exact (Real.sqrt_nonneg 2).not_gt hw
  obtain ⟨s, hs, hs', he, hm⟩ := middle_range hd hD hz hl hr hne hw
  let K := D / Real.sqrt 2
  have hsquare : K ^ 2 = D ^ 2 / 2 := by
    unfold K
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  have ho : ∃ i : ℕ, ∃ k c : ℝ, k ^ 2 = D ^ 2 / 2 ∧
      (∑ q ∈ range 4, pdf (x + z q) * ((k * (z q - z i) - c) ^ 2 - 1 / 4)) ≤ 0 := by
    rcases le_total (pdf (x + z r)) (pdf (x + z l)) with hh | hh
    · obtain ⟨c, hp⟩ := centered_four hc z x hl hr hne hs hs' hh he hm
      exact ⟨l, K, c, hsquare, hp⟩
    have he' : 1 + s = -K * (z l - z r) := by rw [he]; unfold K; ring
    have hm' (q : ℕ) (hq : q ∈ range 4) (hqr : q ≠ r) (hql : q ≠ l) :
        1515 / 1000 * s ≤ -K * (z q - z r) ∧
        -K * (z q - z r) ≤ 1 - 515 / 1000 * s := by
      obtain ⟨ha,hb⟩ := hm q hq hql hqr
      unfold K
      constructor <;> linarith only [ha, hb, he]
    obtain ⟨c, hp⟩ := centered_four hc z x hr hl hne.symm hs hs' hh he' hm'
    exact ⟨r, -K, c, by rw [neg_sq, hsquare], hp⟩
  obtain ⟨i,k,c,hk,hi⟩ := ho
  refine ⟨k, k * z i + c, hk, ?_⟩
  have ha (q : ℕ) : k * z q - (k * z i + c) = k * (z q - z i) - c := by ring
  simpa only [ha] using hi

end
end CollatzLocal.Narrow.Gauss
end
