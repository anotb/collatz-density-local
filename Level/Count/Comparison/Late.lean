module

public import Level.Count.Comparison.LateApply
public import Level.Count.Comparison.LateGridBill
public import Level.Count.Comparison.LateGridTail
public import Level.Count.Comparison.LateRoom
public import Level.Count.Comparison.LateSeedLower
public import Level.Count.Comparison.LateSeedDefs
public import Level.Five.HeadCutVisitBand

public import Level.Count.Comparison.LateInput
public import Level.Descent.Density.Projection

public import Level.Five.LateBands
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.GCongr

/-!
# Error budget for the long visit test

The old power estimate is uniform over the test horizon. We choose
a comparison scale large enough for the conductor interval and small
enough to bound its logarithm. The resulting charge is linear in
the raw mass at each parent duration.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

open LatePrices

variable {d k j : ℕ}

theorem late_price_index (hd : 200000000 ≤ (d : ℝ)) :
    ∃ j, (d : ℝ) ≤ lateLength j ∧ Real.log (lateLength j) ≤ 24 * (d / 200000000 : ℝ) := by
  have h0 : (1 / 12 : ℝ) * lateLength 0 ≤ d := by
    have he : lateLength 0 = 2333417028 := Entry.endpoint.1
    rw [he]
    exact le_trans (by norm_num) hd
  obtain ⟨j, ha, hb⟩ := clock_level_select (S := lateLength) (b := 1)
    (by norm_num) h0 (fun i => (late_bounds i).2.1)
    (fun i => by linarith only [(late_bounds i).2.2, LateSchedule.length_pos i])
  rw [one_mul] at hb
  refine ⟨j, hb, ?_⟩
  have hx : (2 : ℝ) ^ 32 ≤ 2 ^ 32 * (d / 200000000 : ℝ) := by linarith only [hd]
  have hl : Real.log ((2 : ℝ) ^ 32) ≤ 24 := by
    rw [Real.log_pow]
    push_cast
    linarith only [Real.log_two_lt_d9]
  have ht : (lateLength j : ℝ) ≤ 2 ^ 32 * (d / 200000000 : ℝ) := by
    linarith only [ha, hd]
  refine (Real.log_le_log (LateSchedule.length_pos j) ht).trans ?_
  simpa only [mul_div_cancel_left₀ _ (by positivity : (2:ℝ) ^ 32 ≠ 0)] using
    late_log_bound (by positivity) hx (by norm_num) hl

theorem late_price_fourth (hd : 0 < (d : ℝ)) (hk : 0.16 * (d : ℝ) ≤ k)
    (hl : Real.log (lateLength j) ≤ 24 * (d / 200000000 : ℝ)) :
    (32 * g j k) ^ 2 ≤ 25000000 / (d : ℝ) ^ 3 := by
  have hk' : (0 : ℝ) < k := (mul_pos (by norm_num) hd).trans_le hk
  have hp := LatePrices.log_nonneg j
  have hnum : (32 : ℝ)^4 * 384000^4 * (24 / 200000000)^3 ≤ 25000000^2 * 0.16^9 := by
    norm_num
  apply le_of_sq_le_sq _ (by positivity)
  rw [← pow_mul, show 2*2=4 by rfl, mul_pow, g_fourth, ← mul_div_assoc, div_pow,
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (32 : ℝ) ^ 4 * (384000 ^ 4 * (24 * (d / 200000000 : ℝ)) ^ 3) *
        ((d : ℝ) ^ 3) ^ 2 := by gcongr
    _ = ((32:ℝ)^4 * 384000^4 * (24 / 200000000)^3) * (d : ℝ) ^ 9 := by ring
    _ ≤ (25000000^2 * 0.16^9) * (d : ℝ) ^ 9 :=
      mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = (25000000:ℝ) ^ 2 * (0.16 * d)^9 := by ring
    _ ≤ _ := by gcongr

theorem late_price_abs (hd : 0 < (d : ℝ)) (hk : 0.16 * (d : ℝ) ≤ k) :
    32 * h k ≤ 112500 / (d : ℝ) ^ 2 := by
  rw [h, ← mul_div_assoc]
  refine (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_left₀ (by positivity) hk 2)).trans_eq ?_
  rw [mul_pow]
  field_simp
  norm_num

/-- The same pair of prices covers the unrestricted binary horizon. -/
theorem late_price_bits {q B U : ℕ} (hd : 200000000 ≤ (d : ℝ))
    (hk : 0.16 * (d : ℝ) ≤ k) (hkq : k ≤ q) (hq : q ≤ d) (hB : B ≤ U)
    (hU : q ≤ U) (hf : 1585 * q ≤ 1000 * B) :
    BandBound k q (bits U B) (25000000 / (d : ℝ) ^ 3) (112500 / (d : ℝ) ^ 2) := by
  obtain ⟨j, hj, hl⟩ := late_price_index hd
  have hm : 2^20 ≤ k := by
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    linarith only [hk, hd]
  have hp : 0 < (d : ℝ) := by linarith only [hd]
  refine (LateBands.bits_bound_of_le (j := j) hm hkq (hq.trans (Nat.cast_le.mp hj))
    hB hU hf).mono ?_ ?_
  · refine le_trans ?_ (late_price_fourth hp hk hl)
    rw [mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (by norm_num)
  · exact (le_mul_of_one_le_left (h_nonneg _) (by norm_num)).trans (late_price_abs hp hk)

noncomputable def lateScale : ℝ := 3 * 2 ^ 65

theorem lateScale_pos : 0 < lateScale := by unfold lateScale; positivity

/-- Charge at a single parent clock, including its share of the raw count. -/
theorem late_cost {U t q : ℕ} {W : Finset BWord} {f : ResidueGroup U → ℝ}
    (hd : 0 < (d : ℝ)) (hk : k ≤ q) (hq : q ≤ U)
    (hs : Spaced q (0.8 / lateScale) t W)
    (hb : BandBound k q f (25000000 / (d : ℝ) ^ 3) (112500 / (d : ℝ) ^ 2)) :
    lateScale * |weigh t W (detail k q f)| ≤
      32 / (d : ℝ) * (lateScale * ∑ w ∈ W, rawTerm t w) + 250000 / (d : ℝ) ^ 2 := by
  have hc := lateScale_pos
  let a := ∑ w ∈ W, rawTerm t w
  have ha : 0 ≤ a := sum_nonneg fun _ _ => rawTerm_nonneg _ _
  have hh := hb.test hk hq hs (by positivity)
  refine (mul_le_mul_of_nonneg_left hh hc.le).trans ?_
  rw [mul_add, ← mul_assoc lateScale (0.8 / lateScale), mul_div_cancel₀ _ hc.ne']
  have hsq :
      lateScale * (√(0.8 / lateScale * (25000000 / (d : ℝ) ^ 3)) * √a)
        ≤ 32 / (d : ℝ) * (lateScale * a) + 156250 / (d : ℝ) ^ 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt ha]
    calc
      _ = 4 * (32 / (d : ℝ) * (lateScale * a)) * (156250 / (d : ℝ) ^ 2) := by
        field_simp
        ring
      _ ≤ _ := by
        have he := sq_nonneg (32 / (d : ℝ) * (lateScale * a) - 156250 / (d : ℝ) ^ 2)
        linarith only [he]
  refine (add_le_add hsq (le_refl (0.8 * (112500 / (d : ℝ) ^ 2)))).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  rw [← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)

end CollatzLocal.Narrow
end

/-!
# The four unrestricted forecasts

The forecast through exactly q further ones is a reference density.
Every prefix-free subfamily is dominated by this forecast. Its change
under a precision increase is tested by the complete binary law.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

variable {d k q r t : ℕ} {V W : Finset BWord}

theorem lateRaw_nonneg (t k : ℕ) (u : BWord) : 0 ≤ lateRaw t k u :=
  mul_nonneg (rawTerm_nonneg _ _) (refDensity_nonneg _ _)

theorem lateRaw_zero (t : ℕ) (u : BWord) : lateRaw t 0 u = rawTerm t u := by
  simp [lateRaw, refDensity]

theorem lateRaw_term (t k : ℕ) (u : BWord) : lateRaw t k u = Sched.bterm k t u := by
  simp only [lateRaw, rawTerm, Sched.bterm, ite_mul, zero_mul]

theorem lateRaw_append (u : BWord) (hp : BPrefixFree V)
    (hv : ∀ v ∈ V, r + ones v = q) :
    ∑ v ∈ V, lateRaw t r (u ++ v) ≤ lateRaw t q u := by
  have he (v : BWord) := Sched.bterm_append r (t : ℤ) u v
  push_cast at he
  simp only [lateRaw_term, he]
  by_cases hu : BValid (t : ℚ) u
  · obtain ⟨s,hs⟩ := bvalid_iff_exists_int.mp hu
    simp only [ite_eq_left hu, ← mul_sum]
    have hx : Sched.bterm q t u = (bwt u : ℝ) * refDensity q (s : ResidueGroup q) := by
      rw [Sched.bterm, ite_eq_left hu, hs, Rat.num_intCast]
    rw [hx,hs]
    refine mul_le_mul_of_nonneg_left ?_ (Rat.cast_nonneg.mpr (bwt_pos u).le)
    have hz (v : BWord) (h : v ∈ V) : ones v ≤ q := by have := hv v h; omega
    refine le_trans ?_ (sum_bT_refDensity_le hp hz (s : ResidueGroup q))
    refine le_of_eq (sum_congr rfl fun v h => ?_)
    have hq := hv v h
    rw [show q - ones v = r by omega, bT_intCast hq.le]
    rfl
  · simp only [ite_eq_right hu, sum_const_zero, Sched.bterm, le_refl]

theorem lateRaw_project (W : Finset BWord) (h : k ≤ q) (t : ℕ) :
    weigh t W (proj k (refDensity q)) = ∑ u ∈ W, lateRaw t k u := by
  simp only [weigh, lateRaw, Descent.ref_proj h, residueReduction_intCast]

private theorem ref_to_binary (hk : k ≤ q) (hq : 0 < q)
    (hs : Spaced q (0.8 / lateScale) t W) :
    lateScale * |(∑ u ∈ W, lateRaw t k u) - weigh t W (proj k (bits (4*q) (4*q)))| ≤
      0.8 * (64 / (q : ℝ) ^ 2) := by
  have hle : q ≤ 4*q := by omega
  rw [← lateRaw_project W (hk.trans hle), ← weigh_sub]
  have hf := (through_fixed hle (proj_finer hk (refDensity (4*q)))).sub
    (through_fixed hle (proj_finer hk (bits (4*q) (4*q))))
  have he := hs.abs_le hf
  have hc := lateScale_pos
  refine (mul_le_mul_of_nonneg_left he hc.le).trans ?_
  rw [← mul_assoc, mul_div_cancel₀ _ hc.ne']
  exact mul_le_mul_of_nonneg_left (Descent.stop_loss hk hq) (by norm_num)

/-- Cost of extending the unrestricted reference by one stage on a single clock. -/
theorem late_raw_difference (hd : 200000000 ≤ (d : ℝ)) (hk : 0.16 * (d : ℝ) ≤ k)
    (hkq : k ≤ q) (hq : q ≤ d) (hs : Spaced q (0.8 / lateScale) t W) :
    lateScale * ((∑ u ∈ W, lateRaw t q u) - ∑ u ∈ W, lateRaw t k u) ≤
      32 / (d : ℝ) * (lateScale * ∑ w ∈ W, rawTerm t w) + 254000 / (d : ℝ) ^ 2 := by
  have hp : 0 < (d : ℝ) := by linarith only [hd]
  have hq' : 0.16 * (d : ℝ) ≤ q := hk.trans (Nat.cast_le.mpr hkq)
  have hpos : 0 < q := Nat.cast_pos (α := ℝ) |>.mp
    ((by positivity : 0 < 0.16 * (d : ℝ)).trans_le hq')
  have hqU : q ≤ 4*q := by omega
  have hh := late_cost hp hkq hqU hs
    (late_price_bits hd hk hkq hq (le_refl (4*q)) hqU (by omega))
  have hc := lateScale_pos
  have hm := (mul_le_mul_of_nonneg_left (le_abs_self _) hc.le).trans hh
  unfold detail at hm
  rw [weigh_sub] at hm
  have hk' := ref_to_binary hkq hpos hs
  have hn' := ref_to_binary le_rfl hpos hs
  have he : 2 * (0.8 * (64 / (q : ℝ) ^ 2)) ≤ 4000 / (d : ℝ) ^ 2 := by
    rw [← mul_div_assoc, ← mul_div_assoc]
    refine (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (by positivity) hq' 2)).trans_eq ?_
    rw [mul_pow]
    field_simp
    norm_num
  have h₁ := (mul_le_mul_of_nonneg_left (le_abs_self _) hc.le).trans hn'
  have h₂ := (mul_le_mul_of_nonneg_left (neg_le_abs _) hc.le).trans hk'
  simp only [div_eq_mul_inv] at hm he h₁ h₂ ⊢
  linarith only [hm, he, h₁, h₂]

end CollatzLocal.Narrow
end

/-!
# A single terminal test at every precision

When the upper visit count greatly exceeds the conductor, all later
visits are summed before applying the marked estimate. Thus the bound
carries the uniform renewal factor once, independently of the horizon.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

open Five.LateBands

variable {ℓ : ℝ} {D d k q h j m n : ℕ}

theorem detail_lateVisits (hkm : k ≤ m) (hmn : m ≤ n) :
    detail m n (groupMass D (lateVisits ℓ k h)) =
      detail m n (fun y => ∑ i ∈ Ioc m h, groupMass D (visitAt ℓ i) y) := by
  have hs : groupMass D (lateVisits ℓ k h) =
      fun y => ∑ i ∈ Ioc k h, groupMass D (visitAt ℓ i) y :=
    funext fun y => sum_lateVisits ℓ k h (fun w => bT D 0 w (fun _ => 1) y)
  rw [hs, detail_sum m n _ (fun i => groupMass D (visitAt ℓ i)),
    detail_sum m n _ (fun i => groupMass D (visitAt ℓ i))]
  funext y
  symm
  refine sum_subset ?_ ?_
  · intro i hi
    obtain ⟨hm, he⟩ := mem_Ioc.mp hi
    exact mem_Ioc.mpr ⟨hkm.trans_lt hm, he⟩
  intro i hi hmi
  have him : i ≤ m := le_of_not_gt fun h => hmi (mem_Ioc.mpr ⟨h, (mem_Ioc.mp hi).2⟩)
  have hc : ∀ w ∈ visitAt ℓ i, ones w ≤ m :=
    fun w hw => (mem_visitAt.mp hw).2.1.le.trans him
  rw [detail, proj_groupMass_of_le (fun w hw => (hc w hw).trans hmn),
    proj_groupMass_of_le hc, sub_self]

theorem late_visit_band (hd : 200000000 ≤ (d : ℝ)) (hk : 0.16 * (d : ℝ) ≤ k)
    (hq : 4 * q ≤ d) (hD : q ≤ D) (hj : (d : ℝ) ≤ lateLength j)
    (hℓ : 0.02 * (d : ℝ) ≤ ℓ) (hB : lateB ℓ h ≤ D)
    (hkm : k ≤ m) (hmn : m < n) (hnq : n ≤ q) (hr : 25 * n ≤ 26 * m) :
    BandBound m n (groupMass D (lateVisits ℓ k h))
      (0.14 * (32 * LatePrices.g j m) ^ 2) (32 * (6 / (m : ℝ) ^ 2)) := by
  have hm : 2 ^ 20 ≤ m := by
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    linarith only [hd, hk, Nat.cast_le (α := ℝ) |>.mpr hkm]
  have hn := (Nat.cast_le (α := ℝ) |>.mpr (show n ≤ d by omega)).trans hj
  have hpos : 0 ≤ ℓ := by linarith only [hℓ, hd]
  have hfit (i : ℕ) (hi : i ∈ Ioc m h) : headLen n ≤ lateB ℓ i ∧ lateB ℓ i ≤ D := by
    obtain ⟨hmi, hih⟩ := mem_Ioc.mp hi
    refine ⟨Nat.ceil_mono ?_, (VisitFuture.lateB_mono ℓ hih).trans hB⟩
    have h₁ : 25 * (n : ℝ) ≤ 26 * i := by
      exact_mod_cast (show 25 * n ≤ 26 * i by omega)
    have h₂ : 4 * (n : ℝ) ≤ d := by exact_mod_cast (show 4 * n ≤ d by omega)
    have h₃ : 1.584 ≤ L3 := by
      have ht := clockGamma_bounds.2
      rw [clockGamma] at ht
      linarith only [ht]
    linarith only [h₁,h₂,hℓ,mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg i),hd]
  have he := visitMass_energy hpos hmn.le (hnq.trans hD) (kept_subset n)
    (kept_count n) (count_depth hm hmn hr) hfit
  rw [mul_assoc (32 ^ 2 : ℝ)] at he
  have he' := he.trans (energy_scaled 32 hm hmn hr hn)
  have hg := (visitMass_discard hpos (kept n) hfit).trans
    (mul_le_mul_of_nonneg_left (kept_loss (hm.trans hmn.le)) (by norm_num))
  refine ((BandBound.of_detail hmn.le _ _ he' hg).congr
    (detail_lateVisits hkm hmn.le).symm).mono le_rfl ?_
  have hm0 : 0 < m := by omega
  calc
    _ = 32 * (6 / (n : ℝ) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
      (by norm_num) (by positivity) (pow_le_pow_left₀
        (Nat.cast_nonneg _) (Nat.cast_le.mpr hmn.le) 2)) (by norm_num)

theorem late_price_visits (hd : 200000000 ≤ (d : ℝ)) (hk : 0.16 * (d : ℝ) ≤ k)
    (hkq : k ≤ q) (hq : 4 * q ≤ d) (hD : q ≤ D) (hℓ : 0.02 * (d : ℝ) ≤ ℓ)
    (hB : lateB ℓ h ≤ D) :
    BandBound k q (groupMass D (lateVisits ℓ k h))
      (25000000 / (d : ℝ) ^ 3) (112500 / (d : ℝ) ^ 2) := by
  obtain ⟨j, hj, hl⟩ := late_price_index hd
  have hm : 2 ^ 20 ≤ k := by
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    linarith only [hd, hk]
  have hp : 0 < (d : ℝ) := by linarith only [hd]
  exact (combine (A := 32) (C := 32) hm hkq (by norm_num)
    (fun _ _ => late_visit_band hd hk hq hD hj hℓ hB)).mono
      (late_price_fourth hp hk hl) (late_price_abs hp hk)

end CollatzLocal.Narrow
end

/-!
# Propagation of the four mass bounds

At each date we retain the raw upper bounds for the next three
forecasts, together with a reserve for the sum of the remaining
errors. Only the last forecast requires a precision increase.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

variable {j t : ℕ} {W : Finset BWord}

def lateOld (j : ℕ) : ℕ := lateD (j + 3) - lateD j
def lateNew (j : ℕ) : ℕ := lateD (j + 4) - lateD j

theorem lateOld_le (j : ℕ) : lateOld j ≤ lateNew j :=
  Nat.sub_le_sub_right (lateD_mono.monotone (by omega)) _

theorem lateOld_lower (j : ℕ) : 0.16 * (lateD j : ℝ) ≤ lateOld j := by
  have hr : 16 * lateD j ≤ 100 * lateOld j := by
    have := lateD_three_lower j
    unfold lateOld
    omega
  have hs : 16 * (lateD j : ℝ) ≤ 100 * lateOld j := by exact_mod_cast hr
  linarith only [hs]

theorem lateNew_upper (j : ℕ) : 4 * lateNew j ≤ lateD j := by
  have h := lateD_four_upper j
  unfold lateNew
  omega

theorem lateNew_add (j : ℕ) : lateNew j + lateD j = lateD (j + 4) :=
  Nat.sub_add_cancel (lateD_mono.monotone (by omega))

theorem lateOld_add (j : ℕ) : lateOld j + lateD j = lateD (j + 3) :=
  Nat.sub_add_cancel (lateD_mono.monotone (by omega))

theorem lateStep_le (j : ℕ) : lateStep j ≤ lateNew j :=
  Nat.sub_le_sub_right (lateD_mono.monotone (by omega)) _

theorem lateD_real (j : ℕ) : 200000000 ≤ (lateD j : ℝ) := by
  exact_mod_cast lateD_min j

theorem lateD_pos (j : ℕ) : 0 < (lateD j : ℝ) :=
  (by norm_num : (0:ℝ) < 200000000).trans_le (lateD_real j)

theorem late_shape_free (hw : ∀ u ∈ W, LateShape j u) : BPrefixFree W :=
  seed_prefix_free (k := lateD j) fun u hu => ⟨(hw u hu).count,(hw u hu).last⟩

theorem late_shape_next (hw : ∀ u ∈ W, LateShape j u) :
    ∀ x ∈ lateNext j W, LateShape (j + 1) x := by
  intro x hx
  obtain ⟨u,hu,hm⟩ := mem_biUnion.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
  obtain ⟨hs,hc,ht,hb⟩ := mem_lateFresh.mp hv
  have h := hw u hu
  have hl := h.lo
  have hh := h.hi
  have hd := lateD_lt j
  have hr := lateR_lt j
  unfold lateSpan lateStep lateGap at hs
  unfold lateStep lateGap at hb
  exact h.extend hc ht (by omega) (by omega)

/-- At generation j, all four forecast dates through j+3 have bounded mass. -/
structure LateState (t j : ℕ) (W : Finset BWord) : Prop where
  shape : ∀ u ∈ W, LateShape j u
  upper : ∀ i : ℕ, j ≤ i → i ≤ j + 3 →
    lateScale * (∑ u ∈ W, lateRaw t (lateD i - lateD j) u) +
      157500 / (lateD j : ℝ) ≤ 101

theorem LateState.start (hi : LateInput t W) : LateState t 0 W := by
  refine ⟨fun u hu => LateShape.start (hi.shape u hu), ?_⟩
  intro i _ hu
  have hh : lateD i - lateD 0 ∈ ({0,11798941,26258555,38539885} : Finset ℕ) := by
    interval_cases i <;> decide
  have hb : lateScale * (∑ u ∈ W, lateRaw t (lateD i - lateD 0) u) ≤ 100 :=
    hi.upper _ hh
  linarith only [hb,late_charge_le 0]

theorem LateState.mass (h : LateState t j W) :
    lateScale * (∑ u ∈ W, rawTerm t u) ≤ 101 := by
  have hs := h.upper j le_rfl (by omega)
  simp only [Nat.sub_self, lateRaw_zero] at hs
  have hp : 0 ≤ 157500 / (lateD j : ℝ) := by positivity
  exact (le_add_of_nonneg_right hp).trans hs

theorem LateState.increase (h : LateState t j W) (ht : 1 ≤ t) :
    lateScale * (∑ u ∈ W, lateRaw t (lateNew j) u) ≤
      lateScale * (∑ u ∈ W, lateRaw t (lateOld j) u) + 7500 / (lateD j : ℝ) := by
  have he : lateScale * (∑ u ∈ W, (lateRaw t (lateNew j) u - lateRaw t (lateOld j) u))
      ≤ 7500 / (lateD j : ℝ) := by
    refine late_bill (f := fun u => lateRaw t (lateNew j) u - lateRaw t (lateOld j) u)
      h.shape h.mass ?_
    intro T _
    rw [sum_sub_distrib]
    have hq := lateNew_upper j
    refine late_raw_difference (lateD_real j) (lateOld_lower j) (lateOld_le j)
      (by omega) (late_spaced (T := T) ht (lateNew_add j).le ?_)
    intro u hu
    obtain ⟨hm,he⟩ := mem_filter.mp hu
    exact ⟨h.shape u hm,he⟩
  rw [sum_sub_distrib, mul_sub] at he
  linarith only [he]

theorem LateState.next (h : LateState t j W) (ht : 1 ≤ t) :
    LateState t (j + 1) (lateNext j W) := by
  refine ⟨late_shape_next h.shape, ?_⟩
  intro i hl hu
  have hs : (∑ x ∈ lateNext j W, lateRaw t (lateD i - lateD (j + 1)) x) ≤
      ∑ u ∈ W, lateRaw t (lateD i - lateD j) u := by
    rw [sum_lateNext (late_shape_free h.shape)]
    refine sum_le_sum fun u _ => lateRaw_append u (lateFresh_free j) ?_
    intro v hv
    rw [(mem_lateFresh.mp hv).2.1, lateStep]
    have h₁ := lateD_mono.monotone hl
    have h₂ := lateD_lt j
    omega
  have hm := mul_le_mul_of_nonneg_left hs lateScale_pos.le
  have hfee : (0:ℝ) ≤ 7500 / (lateD j : ℝ) := by positivity
  by_cases he : i ≤ j + 3
  · linarith only [hm,h.upper i (by omega) he,late_charge j,hfee]
  have heq : i = j + 4 := by omega
  subst i
  have hn := h.increase ht
  unfold lateNew lateOld at hn
  linarith only [hm,hn,h.upper (j + 3) (by omega) le_rfl,late_charge j]

end CollatzLocal.Narrow
end

/-!
# Cost of moving the projection

All visits with the same parent duration have the same residual target.
Increase their projection once, and charge the omitted fresh prefixes
only on the part still uncompleted. The error is summable over all dates.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

variable {j t U h H : ℕ} {ℓ L : ℝ} {W : Finset BWord} {u : BWord}

theorem late_shift_lower (hu : LateShape j u) (hK : lateD (j + 3) < H)
    (hH : clockGamma * (H : ℝ) ≤ L + 70499) :
    0.02 * (lateD j : ℝ) ≤ lateShift L u := by
  have ha : 116 * (lateD j : ℝ) ≤ 100 * lateD (j + 3) := by
    exact_mod_cast lateD_three_lower j
  have hb : 128 * (lateR j : ℝ) ≤ lateD j := by exact_mod_cast lateR_le j
  have hc : (u.length : ℝ) ≤ 2 * lateD j + (lateR j : ℝ) := by exact_mod_cast hu.hi
  have hn := (mul_le_mul_of_nonneg_right clockGamma_bounds.1.le
    (Nat.cast_nonneg H)).trans hH
  have he := mul_le_mul_of_nonneg_right clockGamma_bounds.2.le
    (Nat.cast_nonneg (lateD j))
  rw [clockGamma] at he
  rw [lateShift,hu.count]
  linarith only [ha,hb,hc,hn,he,lateD_real j,Nat.cast_lt (α := ℝ) |>.mpr hK]

theorem late_shift_height (hu : LateShape j u) (hm : lateD j ≤ H) (hU : lateB L H ≤ U) :
    lateB (lateShift L u) (H - lateD j) ≤ U := by
  have he : lateB (lateShift L u) (H - lateD j) = lateB L H - u.length := by
    rw [lateB, lateB, ← Nat.ceil_sub_natCast, lateShift, hu.count, Nat.cast_sub hm]
    congr 1
    ring
  exact he.trans_le ((Nat.sub_le _ _).trans hU)

theorem late_span_le (hℓ : 0.02 * (lateD j : ℝ) ≤ ℓ) (hi : lateNew j < h) :
    lateSpan j ≤ lateB ℓ h := by
  have h₁ : 100 * (lateStep j : ℝ) ≤ 7 * lateD j := by
    exact_mod_cast (lateStep_bounds j).2
  have h₂ : 100 * (lateGap j : ℝ) ≤ lateD j := by exact_mod_cast (lateGap_bounds j).2
  have h₃ := (lateOld_lower j).trans (Nat.cast_le.mpr ((lateOld_le j).trans hi.le))
  have h₄ := mul_le_mul_of_nonneg_right clockGamma_bounds.2.le (Nat.cast_nonneg h)
  rw [clockGamma] at h₄
  apply Nat.cast_le (α := ℝ) |>.mp
  refine le_trans ?_ (show ℓ + L3 * h ≤ (lateB ℓ h : ℝ) from Nat.le_ceil _)
  unfold lateSpan
  push_cast
  linarith only [hℓ,h₁,h₂,h₃,h₄,lateD_real j]

theorem late_bad_mean (hℓ : 0.02 * (lateD j : ℝ) ≤ ℓ) (hB : lateB ℓ h ≤ U) :
    residueAvg U (groupMass U (lateBad j ℓ (lateNew j) h)) ≤
      32 * (1 / (lateD j : ℝ) ^ 3) := by
  rw [lateBad_mass]
  have hfit (i : ℕ) (hi : i ∈ Ioc (lateNew j) h) :
      lateSpan j ≤ lateB ℓ i ∧ lateB ℓ i ≤ U :=
    ⟨late_span_le hℓ (mem_Ioc.mp hi).1, (VisitFuture.lateB_mono ℓ (mem_Ioc.mp hi).2).trans hB⟩
  have he : lateMiss j ⊆ allWords (lateSpan j) := filter_subset _ _
  refine (visitMass_avg_le (by linarith only [hℓ,lateD_real j] : 0 ≤ ℓ) he hfit).trans ?_
  exact mul_le_mul_of_nonneg_left (late_endpoint_tail j (U := lateSpan j) le_rfl) (by norm_num)

theorem late_bad_cost (hℓ : 0.02 * (lateD j : ℝ) ≤ ℓ) (hB : lateB ℓ h ≤ U)
    (hU : lateNew j ≤ U) (hs : Spaced (lateNew j) (0.8 / lateScale) t W) :
    lateScale * weigh t W (proj (lateNew j) (groupMass U (lateBad j ℓ (lateNew j) h))) ≤
      4000 / (lateD j : ℝ) ^ 2 := by
  let f := groupMass U (lateBad j ℓ (lateNew j) h)
  have hc := lateScale_pos
  have he := hs.abs_le (through_fixed hU (proj_idem (lateNew j) f))
  have hn := proj_nonneg (lateNew j) (show ∀ y, 0 ≤ f y from groupMass_nonneg _)
  have hpos : (fun y => |proj (lateNew j) f y|) = proj (lateNew j) f :=
    funext fun y => abs_of_nonneg (hn y)
  rw [hpos,residueAvg_proj] at he
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans he) hc.le).trans ?_
  rw [← mul_assoc, mul_div_cancel₀ _ hc.ne']
  refine (mul_le_mul_of_nonneg_left (late_bad_mean hℓ hB) (by norm_num : (0:ℝ) ≤ 0.8)).trans ?_
  have hd := lateD_pos j
  field_simp
  linarith only [lateD_real j]

noncomputable def lateLive (t U j H : ℕ) (L : ℝ) (u : BWord) : ℝ :=
  lateTest t U (lateOld j) u (lateVisits (lateShift L u) (lateOld j) (H - lateD j))

noncomputable def lateFull (t U j H : ℕ) (L : ℝ) (u : BWord) : ℝ :=
  lateTest t U (lateNew j) u (lateVisits (lateShift L u) (lateOld j) (H - lateD j))

noncomputable def lateLost (t U j H : ℕ) (L : ℝ) (u : BWord) : ℝ :=
  lateTest t U (lateNew j) u (lateBad j (lateShift L u) (lateNew j) (H - lateD j))

theorem late_change_slice (hℓ : 0.02 * (lateD j : ℝ) ≤ ℓ)
    (hB : lateB ℓ (H - lateD j) ≤ U) (hU : lateNew j ≤ U)
    (hs : Spaced (lateNew j) (0.8 / lateScale) t W)
    (he : ∀ u ∈ W, lateShift L u = ℓ) :
    lateScale * (∑ u ∈ W, (lateLive t U j H L u - lateFull t U j H L u +
      lateLost t U j H L u)) ≤
      32 / (lateD j : ℝ) * (lateScale * ∑ w ∈ W, rawTerm t w) +
        254000 / (lateD j : ℝ) ^ 2 := by
  let V := lateVisits ℓ (lateOld j) (H - lateD j)
  let Z := lateBad j ℓ (lateNew j) (H - lateD j)
  have hh := late_cost (lateD_pos j) (lateOld_le j) hU hs
    (late_price_visits (lateD_real j) (lateOld_lower j) (lateOld_le j)
      (lateNew_upper j) hU hℓ hB)
  have hprice := (mul_le_mul_of_nonneg_left (neg_le_abs _) lateScale_pos.le).trans hh
  have hsum : (∑ u ∈ W, (lateLive t U j H L u - lateFull t U j H L u +
      lateLost t U j H L u)) =
      -weigh t W (detail (lateOld j) (lateNew j) (groupMass U V)) +
        weigh t W (proj (lateNew j) (groupMass U Z)) := by
    rw [weigh,weigh,← sum_neg_distrib,← sum_add_distrib]
    refine sum_congr rfl fun u hu => ?_
    rw [lateLive,lateFull,lateLost,he u hu,detail]
    unfold lateTest V Z
    ring
  rw [hsum, mul_add]
  refine (add_le_add hprice (late_bad_cost hℓ hB hU hs)).trans ?_
  rw [add_assoc, ← add_div]
  norm_num

theorem LateState.change (h : LateState t j W) (ht : 1 ≤ t)
    (hK : lateD (j + 3) < H) (hH : clockGamma * (H : ℝ) ≤ L + 70499)
    (hU : H ≤ U) (hB : lateB L H ≤ U) :
    lateScale * (∑ u ∈ W, (lateLive t U j H L u - lateFull t U j H L u +
      lateLost t U j H L u)) ≤ 7500 / (lateD j : ℝ) := by
  have hl := lateD_mono.monotone (show j ≤ j + 3 by omega)
  have hm : lateD j ≤ H := hl.trans hK.le
  have hQ := lateNew_upper j
  refine late_bill (f := fun u => lateLive t U j H L u - lateFull t U j H L u +
    lateLost t U j H L u) h.shape h.mass ?_
  intro T hT
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hT
  have hx' := h.shape x hx
  refine late_change_slice (late_shift_lower hx' hK hH)
    (late_shift_height hx' hm hB) (by omega)
    (late_spaced (T := x.length) ht (lateNew_add j).le ?_) ?_
  · intro u hu
    obtain ⟨hw,he⟩ := mem_filter.mp hu
    exact ⟨h.shape u hw,he⟩
  intro u hu
  obtain ⟨hw,he⟩ := mem_filter.mp hu
  rw [lateShift,lateShift,he,(h.shape u hw).count,hx'.count]

end CollatzLocal.Narrow
end

/-!
# Terminal visits from the finite forecast

Bookings at distinct stages occupy disjoint ranges of odd counts.
Their sum is bounded by the weight of the full words in the requested
height interval. The remaining projected test vanishes once the forecast
date passes the prescribed horizon.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

variable {t N j U H : ℕ} {L : ℝ} {W : Finset BWord} {u v : BWord}

noncomputable def latePart (L : ℝ) (j H : ℕ) (u : BWord) : Finset BWord :=
  lateVisits (lateShift L u) (lateOld j) (min (lateNew j) (H - lateD j))

noncomputable def lateBooked (t j H : ℕ) (L : ℝ) (u : BWord) : ℝ :=
  ∑ v ∈ latePart L j H u, rawTerm t (u ++ v)

theorem late_booked_word (hu : LateShape j u) (hK : lateD (j + 3) < H)
    (hv : v ∈ latePart L j H u) :
    u ++ v ∈ lateVisits L (lateD (j + 3)) (min (lateD (j + 4)) H) ∧
      (boff (u ++ v) : ℝ) ≤ 1 := by
  obtain ⟨ha,hb,hl,ht⟩ := mem_lateVisits.mp hv
  have hn : v ≠ [] := by rintro rfl; rw [ones_nil] at ha; omega
  have he := hu.count
  have ho := lateOld_add j
  have hf := lateNew_add j
  have hc : ones u + ones v ≤ lateD (j + 4) := by omega
  refine ⟨mem_lateVisits.mpr ⟨?_,?_,?_,?_⟩, hu.offset hc⟩
  · rw [ones_append]
    omega
  · rw [ones_append]
    omega
  · rw [lateShift_b] at hl
    have hp : 0 < v.length := List.length_pos_iff.mpr hn
    rw [List.length_append]
    omega
  · rwa [List.getLast?_append_of_ne_nil u hn]

theorem late_booked_bound (h : LateState t j W) (hK : lateD (j + 3) < H) (L : ℝ) :
    ∑ u ∈ W, lateBooked t j H L u ≤
      lateRoom t L (lateD (j + 3)) (min (lateD (j + 4)) H) := by
  let V := W.biUnion fun u => (latePart L j H u).image fun v => u ++ v
  have hs : V ⊆ lateVisits L (lateD (j + 3)) (min (lateD (j + 4)) H) := by
    intro w hw
    obtain ⟨u,hu,hm⟩ := mem_biUnion.mp hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
    exact (late_booked_word (h.shape u hu) hK hv).1
  calc
    _ = ∑ w ∈ V, if (boff w : ℝ) ≤ 1 then rawTerm t w else 0 := by
      unfold V
      rw [seed_prefix_sum (late_shape_free h.shape) (latePart L j H)]
      refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
      rw [ite_eq_left (late_booked_word (h.shape u hu) hK hv).2]
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg hs fun w _ _ => ?_
      split
      · exact rawTerm_nonneg _ _
      exact le_rfl

theorem late_reassign (hu : LateShape j u) (hK : lateD (j + 3) < H)
    (hH : clockGamma * (H : ℝ) ≤ L + 70499) (hU : H ≤ U) (t : ℕ) :
    lateFull t U j H L u ≤ lateBooked t j H L u +
      (lateLost t U j H L u + ∑ v ∈ lateFresh j, lateLive t U (j + 1) H L (u ++ v)) := by
  have hm := lateD_mono.monotone (show j ≤ j+3 by omega)
  have hq : lateNew j ≤ U := by have := lateNew_upper j; omega
  have hfit (w : BWord)
      (hw : w ∈ lateVisits (lateShift L u) (lateNew j) (H - lateD j)) :
      lateSpan j ≤ w.length :=
    (late_span_le (late_shift_lower hu hK hH) (mem_lateVisits.mp hw).1).trans_eq
      (mem_lateVisits.mp hw).2.2.1.symm
  rw [lateFull, late_test_split (lateOld_le j) hq]
  refine add_le_add le_rfl ((late_reparent (lateStep_le j)
    ((Nat.sub_le H (lateD j)).trans hU) hfit u t).trans_eq ?_)
  refine congrArg (lateLost t U j H L u + ·) (sum_congr rfl fun v hv => ?_)
  have ho := (mem_lateFresh.mp hv).2.1
  have hd : lateD (j + 1) ≤ lateD (j + 4) := lateD_mono.monotone (by omega)
  have he : lateNew j - ones v = lateOld (j + 1) := by
    rw [ho,lateNew,lateStep,lateOld,show j+1+3=j+4 by omega]
    have := lateD_lt j
    omega
  have hf : H - lateD j - ones v = H - lateD (j + 1) := by
    rw [ho,lateStep]
    have := lateD_lt j
    omega
  rw [lateLive,lateShift_append,he,hf]

theorem LateState.advance (h : LateState t j W) (ht : 1 ≤ t)
    (hK : lateD (j + 3) < H) (hH : clockGamma * (H : ℝ) ≤ L + 70499)
    (hU : H ≤ U) (hB : lateB L H ≤ U) :
    lateScale * (∑ u ∈ W, lateLive t U j H L u) ≤
      lateScale * lateRoom t L (lateD (j + 3)) (min (lateD (j + 4)) H) +
      lateScale * (∑ x ∈ lateNext j W, lateLive t U (j + 1) H L x) +
        7500 / (lateD j : ℝ) := by
  have hb := h.change ht hK hH hU hB
  rw [sum_add_distrib, sum_sub_distrib] at hb
  have hs := sum_le_sum fun u hu => late_reassign (h.shape u hu) hK hH hU t
  rw [sum_add_distrib, sum_add_distrib,
    ← sum_lateNext (late_shape_free h.shape) j (lateLive t U (j + 1) H L)] at hs
  linarith only [hb,mul_le_mul_of_nonneg_left hs lateScale_pos.le,
    mul_le_mul_of_nonneg_left (late_booked_bound h hK L) lateScale_pos.le]

theorem late_live_zero (hK : H ≤ lateD (j + 3)) (t U : ℕ) (L : ℝ) (u : BWord) :
    lateLive t U j H L u = 0 := by
  have he : lateVisits (lateShift L u) (lateOld j) (H - lateD j) = ∅ := by
    refine eq_empty_of_forall_notMem fun w hw => ?_
    obtain ⟨ha,hb,_⟩ := mem_lateVisits.mp hw
    unfold lateOld at ha
    omega
  rw [lateLive,lateTest_sum,he,sum_empty]

private theorem late_bound_aux (ht : 1 ≤ t) (hH : clockGamma * (H : ℝ) ≤ L + 70499)
    (hU : H ≤ U) (hB : lateB L H ≤ U) (r : ℕ)
    (h : LateState t j W) (hr : H ≤ lateD (j + r + 3)) :
    lateScale * (∑ u ∈ W, lateLive t U j H L u) ≤
      lateScale * lateRoom t L (lateD (j + 3)) H + 157500 / (lateD j : ℝ) := by
  induction r generalizing j W with
  | zero =>
    rw [Nat.add_zero] at hr
    simp only [late_live_zero hr, sum_const_zero, mul_zero]
    exact add_nonneg (mul_nonneg lateScale_pos.le (lateRoom_nonneg ..)) (by positivity)
  | succ r ih =>
    rcases le_or_gt H (lateD (j + 3)) with he | he
    · simp only [late_live_zero he, sum_const_zero, mul_zero]
      exact add_nonneg (mul_nonneg lateScale_pos.le (lateRoom_nonneg ..)) (by positivity)
    have hnext := ih (h.next ht) (by rwa [show j+1+r+3=j+(r+1)+3 by omega])
    rw [show j+1+3=j+4 by omega] at hnext
    have hc : lateD (j + 3) ≤ lateD (j + 4) := (lateD_lt (j + 3)).le
    rw [lateRoom_split t L H hc]
    linarith only [h.advance ht he hH hU hB,hnext,late_charge j]

theorem LateState.bound (h : LateState t j W) (ht : 1 ≤ t)
    (hH : clockGamma * (H : ℝ) ≤ L + 70499) (hU : H ≤ U) (hB : lateB L H ≤ U) :
    lateScale * (∑ u ∈ W, lateLive t U j H L u) ≤
      lateScale * lateRoom t L (lateD (j + 3)) H + 0.0008 := by
  have hg (n : ℕ) : n ≤ lateD n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (lateD_lt n))
  exact (late_bound_aux ht hH hU hB H h ((show H ≤ j+H+3 by omega).trans (hg _))).trans
    (add_le_add le_rfl (late_charge_le j))

/-- All heights above the finite comparison, with the same constant excess. -/
theorem late_pack (ht : 1 ≤ t) (hi : LateInput t W) (hL : 149999998 ≤ clockLevel N t) :
    VisitPack N t := by
  have hN : 0 < N := by
    by_contra! hn
    have he : N = 0 := by omega
    norm_num [he,clockLevel,Real.logb] at hL
  have hpos : 0 ≤ clockLevel N t := by linarith only [hL]
  obtain ⟨H,hl,hu⟩ := lateRoom_horizon hpos
  let U := H + lateB (clockLevel N t) H
  have hU : H ≤ U := Nat.le_add_right _ _
  have hB : lateB (clockLevel N t) H ≤ U := Nat.le_add_left _ _
  have h := LateState.start hi
  have hstart : 0.001 ≤ lateScale * ∑ u ∈ W, lateLive t U 0 H (clockLevel N t) u := by
    refine (late_seed_lower hi hL hl hU).trans_eq ?_
    refine congrArg (lateScale * ·) (sum_congr rfl fun u hm => ?_)
    have hd : (lateD 0 : ℝ) = 211308591 := by rw [lateD_zero]; norm_num
    rw [lateLive,lateTest,lateShift,(h.shape u hm).count,hd]
    rfl
  have hb := h.bound ht hu hU hB
  apply lateRoom_pack (k := lateD (0+3)) ht hN hpos hu
  change 0.0001 ≤ lateScale * _
  linarith only [hb,hstart]

theorem late_level_of_ratio {m d : ℕ} (ht : 1 ≤ t) (hN : 2 ^ d * t ≤ N) (he : m + 2 = d) :
    (m : ℝ) ≤ clockLevel N t := by
  subst d
  have ha : (2 : ℝ) ^ (m + 2) * t ≤ N := by exact_mod_cast hN
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hb : (2 : ℝ) ^ m ≤ (N : ℝ) / (9/4) / t := by
    rw [le_div_iff₀ ht', le_div_iff₀ (by norm_num : (0 : ℝ) < 9/4)]
    refine le_trans ?_ ha
    rw [pow_add, mul_right_comm _ _ (9/4:ℝ)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by norm_num) (by positivity)) ht'.le
  have hr := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hb
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num),mul_one] at hr
  exact hr

theorem late_pack_of_ratio (ht : 1 ≤ t) (hi : LateInput t W)
    (hN : 2 ^ (150000000 : ℕ) * t ≤ N) : VisitPack N t := by
  have h := late_level_of_ratio (m := 149999998) (d := 150000000) ht hN (by decide)
  apply late_pack ht hi
  exact_mod_cast h

end CollatzLocal.Narrow
end
