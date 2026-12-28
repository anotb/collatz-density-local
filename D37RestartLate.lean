module

public import D37Restart67
public import ResetFlow
import all ResetInitial
public import FourthReset
import all FourthReset

/-! The late comparison with a translated strip. An odd numerator improves
    the slice constant to .38. Carrying the height-144 forecast C through
    the renewal gives the smaller summable cost 21 (620 C+900) / d. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Restart.Renewal
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five
variable {ξ C : ℝ}

section Shape
structure LateShape (ξ : ℝ) (j : ℕ) (u : BWord) : Prop where
  count : ones u = lateD j
  last : u.getLast? = some true
  lo : 2 * lateD j ≤ u.length + lateR j
  hi : u.length ≤ 2 * lateD j + lateR j
  base : ξ ≤ 3 / 4
  left : ξ ≤ (boff u : ℝ)
  right : (boff u : ℝ) ≤ ξ + 1 / 2 ^ 67 + 1 / 2 ^ 77 - 1 / 2 ^ (78 + j)

private theorem index_margin (j : ℕ) : 100 * (79 + j) ≤ lateD j := by
  induction j with
  | zero => decide
  | succ j ih =>
    have h := lateD_min j
    have h' := lateD_lower j
    omega

private theorem offset_count (w : BWord) : boff w ≤ 3 ^ ones w := by
  induction w with
  | nil => simp [boff]
  | cons b w ih =>
    rw [boff]
    cases b with
    | false =>
      rw [show ones (false :: w) = ones w by simp [ones]]
      simp only [Bool.false_eq_true, ↓reduceIte]
      linarith only [ih, boff_nonneg w]
    | true =>
      rw [show ones (true :: w) = ones w + 1 by simp [ones], pow_succ]
      simp only [↓reduceIte]
      linarith only [ih, one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 3) (n := ones w)]

variable {j : ℕ} {u v : BWord}

theorem LateShape.start (hξ : ξ ≤ 3 / 4) (h : ones u = 211308591 ∧ u.getLast? = some true ∧
    2 * 211308591 ≤ u.length + 1172892 ∧ u.length ≤ 2 * 211308591 + 1172892 ∧
    ξ ≤ (boff u : ℝ) ∧ (boff u : ℝ) ≤ ξ + 1 / 2 ^ 67 + 1 / 2 ^ 78) :
    LateShape ξ 0 u := by
  obtain ⟨hc, ht, hl, hu, ha, hb⟩ := h
  exact ⟨hc, ht, hl, hu, hξ, ha, by linarith only [hb]⟩

theorem LateShape.pack (h : LateShape ξ j u) {d c : ℕ}
    (hd : d ≤ lateD (j + 4)) (hc : c ≤ 79 + j) :
    (3 : ℝ) ^ d / 2 ^ u.length ≤ 1 / 2 ^ c := by
  apply dyadic_margin
  have h₁ := index_margin j
  have h₂ := lateR_le j
  have h₃ := lateD_four_upper j
  have h₄ := h.lo
  omega

theorem LateShape.increment (h : LateShape ξ j u) (hv : ones u + ones v ≤ lateD (j + 4)) :
    (boff (u ++ v) : ℝ) ≤ (boff u : ℝ) + 1 / 2 ^ (79 + j) := by
  have hb : (boff v : ℝ) ≤ 3 ^ ones v := by exact_mod_cast offset_count v
  rw [boff_append, Rat.cast_add, Rat.cast_mul]
  apply add_le_add_right
  refine (mul_le_mul_of_nonneg_left hb (Rat.cast_nonneg.mpr (bwt_pos u).le)).trans ?_
  unfold bwt
  push_cast
  rw [div_mul_eq_mul_div, ← pow_add]
  exact h.pack hv le_rfl

private theorem reserve_half (j : ℕ) :
    (1 : ℝ) / 2 ^ (78 + j) = 2 * (1 / 2 ^ (79 + j)) := by
  rw [show 79 + j = 78 + j + 1 by omega, pow_succ]
  field_simp

theorem LateShape.extend (h : LateShape ξ j u) (hv : ones v = lateStep j)
    (hlast : v.getLast? = some true)
    (hl : 2 * lateD (j + 1) ≤ u.length + v.length + lateR (j + 1))
    (hu : u.length + v.length ≤ 2 * lateD (j + 1) + lateR (j + 1)) :
    LateShape ξ (j + 1) (u ++ v) := by
  have hc : ones u + ones v = lateD (j + 1) := by
    rw [h.count, hv, lateStep, Nat.add_sub_of_le (lateD_lt j).le]
  refine ⟨(ones_append ..).trans hc, ?_, by rwa [List.length_append],
    by rwa [List.length_append], h.base, ?_, ?_⟩
  · have hn : v ≠ [] := by rintro rfl; simp at hlast
    rwa [List.getLast?_append_of_ne_nil u hn]
  · rw [boff_append, Rat.cast_add, Rat.cast_mul]
    exact h.left.trans (le_add_of_nonneg_right (mul_nonneg
      (Rat.cast_nonneg.mpr (bwt_pos u).le) (Rat.cast_nonneg.mpr (boff_nonneg v))))
  · have he := h.increment (v := v) (hc.le.trans (lateD_mono.monotone (by omega)))
    rw [show 78 + (j + 1) = 79 + j by omega]
    linarith only [h.right, reserve_half j, he]

theorem LateShape.offset (h : LateShape ξ j u) (hv : ones u + ones v ≤ lateD (j + 4)) :
    (boff (u ++ v) : ℝ) ≤ 1 := by
  have hp : (0 : ℝ) ≤ 1 / 2 ^ (79 + j) := by positivity
  linarith only [h.increment hv, h.base, h.right, reserve_half j, hp]

theorem late_spaced {t j T q : ℕ} {W : Finset BWord} (ht : 1 ≤ t)
    (hq : q + lateD j ≤ lateD (j + 4))
    (hw : ∀ u ∈ W, LateShape ξ j u ∧ u.length = T) :
    Spaced q (0.38 / (3 * 2 ^ 65)) t W := by
  rcases W.eq_empty_or_nonempty with h | ⟨u, hu⟩
  · intro g
    rw [h, weigh, sum_empty, CollatzPosDens.residueAvg_def]
    positivity
  obtain ⟨hs, rfl⟩ := hw u hu
  refine Active.odd_strip_spaced (S := u.length) (b := ξ) (a := 1 / 2 ^ 67 + 1 / 2 ^ 77)
    (D := lateD j)
    ht (by positivity) ?_ ?_
  · intro w h
    obtain ⟨hx, he⟩ := hw w h
    refine ⟨he, hx.count, hx.last, hx.left, ?_⟩
    linarith only [hx.right, show (0 : ℝ) ≤ 1 / 2 ^ (78 + j) by positivity]
  linarith only [hs.pack hq (show 79 ≤ 79 + j by omega)]

private theorem weaken {q t : ℕ} {W : Finset BWord}
    (h : Spaced q (0.38 / lateScale) t W) : Spaced q (0.8 / lateScale) t W := by
  intro g
  refine (h g).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by norm_num) lateScale_pos.le) ?_)
  rw [residueAvg_def]
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => abs_nonneg _)

end Shape

section Prices
variable {d k j : ℕ} {W : Finset BWord}

theorem sharp_cost {U t q : ℕ} {W : Finset BWord} {f : ResidueGroup U → ℝ}
    (hd : 0 < (d : ℝ)) (hk : k ≤ q) (hq : q ≤ U)
    (hs : Spaced q (0.38 / lateScale) t W)
    (hb : BandBound k q f (25000000 / (d : ℝ) ^ 3) (112500 / (d : ℝ) ^ 2)) :
    lateScale * |weigh t W (detail k q f)| ≤
      512 / (d : ℝ) * (lateScale * ∑ w ∈ W, rawTerm t w) + 48000 / (d : ℝ) ^ 2 := by
  have hc := lateScale_pos
  let a := ∑ w ∈ W, rawTerm t w
  have ha : 0 ≤ a := sum_nonneg fun _ _ => rawTerm_nonneg _ _
  have hh := hb.test hk hq hs (by positivity)
  refine (mul_le_mul_of_nonneg_left hh hc.le).trans ?_
  rw [mul_add, ← mul_assoc lateScale (0.38 / lateScale), mul_div_cancel₀ _ hc.ne']
  have hsq :
      lateScale * (√(0.38 / lateScale * (25000000 / (d : ℝ) ^ 3)) * √a)
        ≤ 512 / (d : ℝ) * (lateScale * a) + 4638.671875 / (d : ℝ) ^ 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt ha]
    calc
      _ = 4 * (512 / (d : ℝ) * (lateScale * a)) * (4638.671875 / (d : ℝ) ^ 2) := by
        field_simp
        ring
      _ ≤ _ := by
        have he := sq_nonneg (512 / (d : ℝ) * (lateScale * a) - 4638.671875 / (d : ℝ) ^ 2)
        linarith only [he]
  refine (add_le_add hsq (le_refl (0.38 * (112500 / (d : ℝ) ^ 2)))).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  rw [← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)

private theorem duration_count (hw : ∀ u ∈ W, LateShape ξ j u) :
    ((W.image List.length).card : ℝ) ≤ 0.016 * lateD j := by
  have hs : W.image List.length ⊆ Icc (2 * lateD j - lateR j) (2 * lateD j + lateR j) := by
    intro s hs
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hs
    exact mem_Icc.mpr ⟨Nat.sub_le_iff_le_add.mpr (hw u hu).lo, (hw u hu).hi⟩
  have hc := card_le_card hs
  rw [Nat.card_Icc] at hc
  have hx : 1000 * (W.image List.length).card ≤ 16 * lateD j := by
    have h := lateR_width j
    omega
  have hx' : 1000 * ((W.image List.length).card : ℝ) ≤ 16 * lateD j := by exact_mod_cast hx
  linarith only [hx']

theorem wide_bill {j t : ℕ} {W : Finset BWord} {f : BWord → ℝ}
    (hw : ∀ u ∈ W, LateShape ξ j u)
    (hm : 3 * 2 ^ 65 * ∑ u ∈ W, rawTerm t u ≤ 101)
    (hp : ∀ T ∈ W.image List.length,
      3 * 2 ^ 65 * (∑ u ∈ W.filter (fun u => u.length = T), f u) ≤
        32 / (lateD j : ℝ) *
          (3 * 2 ^ 65 * ∑ u ∈ W.filter (fun u => u.length = T), rawTerm t u) +
          254000 / (lateD j : ℝ) ^ 2) :
    3 * 2 ^ 65 * (∑ u ∈ W, f u) ≤ 7500 / (lateD j : ℝ) := by
  have hd' : 0 < lateD j := (by decide : 0 < 200000000).trans_le (lateD_min j)
  have hd : 0 < (lateD j : ℝ) := Nat.cast_pos.mpr hd'
  have grouped (g : BWord → ℝ) :
      (∑ T ∈ W.image List.length, ∑ u ∈ W.filter (fun u => u.length = T), g u) =
        ∑ u ∈ W, g u :=
    sum_fiberwise_of_maps_to (g := List.length) (fun _ h => mem_image_of_mem _ h) g
  have hs := sum_le_sum hp
  rw [← mul_sum, grouped f, sum_add_distrib, ← mul_sum, ← mul_sum,
    grouped (rawTerm t), sum_const, nsmul_eq_mul] at hs
  refine hs.trans ((add_le_add (mul_le_mul_of_nonneg_left hm (by positivity))
    (mul_le_mul_of_nonneg_right (duration_count hw) (by positivity))).trans ?_)
  calc
    _ = 7296 / (lateD j : ℝ) := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) hd.le

theorem tight_bill (hc : 0 ≤ C) {j t : ℕ} {W : Finset BWord} {f : BWord → ℝ}
    (hw : ∀ u ∈ W, LateShape ξ j u)
    (hm : 3 * 2 ^ 65 * ∑ u ∈ W, rawTerm t u ≤ 1.2 * C + 0.057)
    (hp : ∀ T ∈ W.image List.length,
      3 * 2 ^ 65 * (∑ u ∈ W.filter (fun u => u.length = T), f u) ≤
        512 / (lateD j : ℝ) *
          (3 * 2 ^ 65 * ∑ u ∈ W.filter (fun u => u.length = T), rawTerm t u) +
          52000 / (lateD j : ℝ) ^ 2) :
    3 * 2 ^ 65 * (∑ u ∈ W, f u) ≤ (620 * C + 900) / (lateD j : ℝ) := by
  have hd' : 0 < lateD j := (by decide : 0 < 200000000).trans_le (lateD_min j)
  have hd : 0 < (lateD j : ℝ) := Nat.cast_pos.mpr hd'
  have grouped (g : BWord → ℝ) :
      (∑ T ∈ W.image List.length, ∑ u ∈ W.filter (fun u => u.length = T), g u) =
        ∑ u ∈ W, g u :=
    sum_fiberwise_of_maps_to (g := List.length) (fun _ h => mem_image_of_mem _ h) g
  have hs := sum_le_sum hp
  rw [← mul_sum, grouped f, sum_add_distrib, ← mul_sum, ← mul_sum,
    grouped (rawTerm t), sum_const, nsmul_eq_mul] at hs
  refine hs.trans ((add_le_add (mul_le_mul_of_nonneg_left hm (by positivity))
    (mul_le_mul_of_nonneg_right (duration_count hw) (by positivity))).trans ?_)
  calc
    _ = (614.4 * C + 861.184) / (lateD j : ℝ) := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hc]) hd.le

theorem charge (hc : 0 ≤ C) (j : ℕ) :
    (21 * (620 * C + 900)) / (lateD (j + 1) : ℝ) + (620 * C + 900) / (lateD j : ℝ) ≤
      (21 * (620 * C + 900)) / (lateD j : ℝ) := by
  have h := mul_le_mul_of_nonneg_left (late_charge j)
    (show 0 ≤ (620 * C + 900) / 7500 by positivity)
  rw [mul_add, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc] at h
  rw [show (620 * C + 900) / 7500 * 157500 = 21 * (620 * C + 900) by ring,
    show (620 * C + 900) / 7500 * 7500 = 620 * C + 900 by ring] at h
  exact h
end Prices

section Propagation
variable {j t : ℕ} {W : Finset BWord}

theorem late_shape_free (hw : ∀ u ∈ W, LateShape ξ j u) : BPrefixFree W :=
  seed_prefix_free (k := lateD j) fun u hu => ⟨(hw u hu).count,(hw u hu).last⟩

theorem late_shape_next (hw : ∀ u ∈ W, LateShape ξ j u) :
    ∀ x ∈ lateNext j W, LateShape ξ (j + 1) x := by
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
structure LateState (ξ C : ℝ) (t j : ℕ) (W : Finset BWord) : Prop where
  budget : 0 ≤ C ∧ C ≤ 78
  shape : ∀ u ∈ W, LateShape ξ j u
  upper : ∀ i : ℕ, j ≤ i → i ≤ j + 3 →
    lateScale * (∑ u ∈ W, lateRaw t (lateD i - lateD j) u) +
      157500 / (lateD j : ℝ) ≤ 1.2 * C + 0.057

theorem LateState.start (hi : LateInput ξ t W) (hξ : ξ ≤ 3/4) (hc : 0 ≤ C ∧ C ≤ 78)
    (hm : ∀ k ∈ ({0,11798941,26258555,38539885} : Finset ℕ),
      lateScale * ∑ u ∈ W, lateRaw t k u ≤ 1.2 * (C + 0.046)) : LateState ξ C t 0 W := by
  refine ⟨hc,fun u hu => LateShape.start hξ (hi.shape u hu), ?_⟩
  intro i _ hu
  have hh : lateD i - lateD 0 ∈ ({0,11798941,26258555,38539885} : Finset ℕ) := by
    interval_cases i <;> decide
  have hb : lateScale * (∑ u ∈ W, lateRaw t (lateD i - lateD 0) u) ≤ 1.2 * (C + 0.046) :=
    hm _ hh
  linarith only [hb,late_charge_le 0]

theorem LateState.mass' (h : LateState ξ C t j W) :
    lateScale * (∑ u ∈ W, rawTerm t u) ≤ 1.2 * C + 0.057 := by
  have hs := h.upper j le_rfl (by omega)
  simp only [Nat.sub_self, lateRaw_zero] at hs
  have hp : 0 ≤ 157500 / (lateD j : ℝ) := by positivity
  exact (le_add_of_nonneg_right hp).trans hs

theorem LateState.mass (h : LateState ξ C t j W) :
    lateScale * (∑ u ∈ W, rawTerm t u) ≤ 101 := by
  linarith only [h.mass', h.budget.2]

theorem LateState.increase (h : LateState ξ C t j W) (ht : 1 ≤ t) :
    lateScale * (∑ u ∈ W, lateRaw t (lateNew j) u) ≤
      lateScale * (∑ u ∈ W, lateRaw t (lateOld j) u) + 7500 / (lateD j : ℝ) := by
  have he : lateScale * (∑ u ∈ W, (lateRaw t (lateNew j) u - lateRaw t (lateOld j) u))
      ≤ 7500 / (lateD j : ℝ) := by
    refine wide_bill (f := fun u => lateRaw t (lateNew j) u - lateRaw t (lateOld j) u)
      h.shape h.mass ?_
    intro T _
    rw [sum_sub_distrib]
    have hq := lateNew_upper j
    refine late_raw_difference (lateD_real j) (lateOld_lower j) (lateOld_le j)
      (by omega) (weaken (late_spaced (ξ := ξ) (T := T) ht (lateNew_add j).le ?_))
    intro u hu
    obtain ⟨hm,he⟩ := mem_filter.mp hu
    exact ⟨h.shape u hm,he⟩
  rw [sum_sub_distrib, mul_sub] at he
  linarith only [he]

theorem LateState.next (h : LateState ξ C t j W) (ht : 1 ≤ t) :
    LateState ξ C t (j + 1) (lateNext j W) := by
  refine ⟨h.budget, late_shape_next h.shape, ?_⟩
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

end Propagation

section Shift

variable {j t U H : ℕ} {ℓ L : ℝ} {W : Finset BWord} {u v : BWord}

theorem late_shift_lower (hu : LateShape ξ j u) (hK : lateD (j + 3) < H)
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

theorem late_shift_height (hu : LateShape ξ j u) (hm : lateD j ≤ H) (hU : lateB L H ≤ U) :
    lateB (lateShift L u) (H - lateD j) ≤ U := by
  have he : lateB (lateShift L u) (H - lateD j) = lateB L H - u.length := by
    rw [lateB, lateB, ← Nat.ceil_sub_natCast, lateShift, hu.count, Nat.cast_sub hm]
    congr 1
    ring
  exact he.trans_le ((Nat.sub_le _ _).trans hU)

theorem late_change_slice (hℓ : 0.02 * (lateD j : ℝ) ≤ ℓ)
    (hB : lateB ℓ (H - lateD j) ≤ U) (hU : lateNew j ≤ U)
    (hs : Spaced (lateNew j) (0.38 / lateScale) t W)
    (he : ∀ u ∈ W, lateShift L u = ℓ) :
    lateScale * (∑ u ∈ W, (lateLive t U j H L u - lateFull t U j H L u +
      lateLost t U j H L u)) ≤
      512 / (lateD j : ℝ) * (lateScale * ∑ w ∈ W, rawTerm t w) +
        52000 / (lateD j : ℝ) ^ 2 := by
  let V := lateVisits ℓ (lateOld j) (H - lateD j)
  let Z := lateBad j ℓ (lateNew j) (H - lateD j)
  have hh := sharp_cost (lateD_pos j) (lateOld_le j) hU hs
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
  refine (add_le_add hprice (late_bad_cost hℓ hB hU (weaken hs))).trans ?_
  rw [add_assoc, ← add_div]
  norm_num

theorem LateState.change (h : LateState ξ C t j W) (ht : 1 ≤ t)
    (hK : lateD (j + 3) < H) (hH : clockGamma * (H : ℝ) ≤ L + 70499)
    (hU : H ≤ U) (hB : lateB L H ≤ U) :
    lateScale * (∑ u ∈ W, (lateLive t U j H L u - lateFull t U j H L u +
      lateLost t U j H L u)) ≤ (620 * C + 900) / (lateD j : ℝ) := by
  have hl := lateD_mono.monotone (show j ≤ j + 3 by omega)
  have hm : lateD j ≤ H := hl.trans hK.le
  have hQ := lateNew_upper j
  refine tight_bill h.budget.1 (f := fun u => lateLive t U j H L u - lateFull t U j H L u +
    lateLost t U j H L u) h.shape h.mass' ?_
  intro T hT
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hT
  have hx' := h.shape x hx
  refine late_change_slice (late_shift_lower hx' hK hH)
    (late_shift_height hx' hm hB) (by omega)
    (late_spaced (ξ := ξ) (T := x.length) ht (lateNew_add j).le ?_) ?_
  · intro u hu
    obtain ⟨hw,he⟩ := mem_filter.mp hu
    exact ⟨h.shape u hw,he⟩
  intro u hu
  obtain ⟨hw,he⟩ := mem_filter.mp hu
  rw [lateShift,lateShift,he,(h.shape u hw).count,hx'.count]

theorem late_booked_word (hu : LateShape ξ j u) (hK : lateD (j + 3) < H)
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

theorem late_booked_bound (h : LateState ξ C t j W) (hK : lateD (j + 3) < H) (L : ℝ) :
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

theorem late_reassign (hu : LateShape ξ j u) (hK : lateD (j + 3) < H)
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

theorem LateState.advance (h : LateState ξ C t j W) (ht : 1 ≤ t)
    (hK : lateD (j + 3) < H) (hH : clockGamma * (H : ℝ) ≤ L + 70499)
    (hU : H ≤ U) (hB : lateB L H ≤ U) :
    lateScale * (∑ u ∈ W, lateLive t U j H L u) ≤
      lateScale * lateRoom t L (lateD (j + 3)) (min (lateD (j + 4)) H) +
      lateScale * (∑ x ∈ lateNext j W, lateLive t U (j + 1) H L x) +
        (620 * C + 900) / (lateD j : ℝ) := by
  have hb := h.change ht hK hH hU hB
  rw [sum_add_distrib, sum_sub_distrib] at hb
  have hs := sum_le_sum fun u hu => late_reassign (h.shape u hu) hK hH hU t
  rw [sum_add_distrib, sum_add_distrib,
    ← sum_lateNext (late_shape_free h.shape) j (lateLive t U (j + 1) H L)] at hs
  linarith only [hb,mul_le_mul_of_nonneg_left hs lateScale_pos.le,
    mul_le_mul_of_nonneg_left (late_booked_bound h hK L) lateScale_pos.le]

private theorem late_bound_aux (ht : 1 ≤ t) (hH : clockGamma * (H : ℝ) ≤ L + 70499)
    (hU : H ≤ U) (hB : lateB L H ≤ U) (r : ℕ)
    (h : LateState ξ C t j W) (hr : H ≤ lateD (j + r + 3)) :
    lateScale * (∑ u ∈ W, lateLive t U j H L u) ≤
      lateScale * lateRoom t L (lateD (j + 3)) H + (21 * (620 * C + 900)) / (lateD j : ℝ) := by
  have hpos := h.budget.1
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
    linarith only [h.advance ht he hH hU hB,hnext,charge h.budget.1 j]

end Shift

section Terminal
variable {t N U H : ℕ} {L : ℝ} {W : Finset BWord}
open Fourth (Visit strip strip_mem)
attribute [local irreducible] strip

private theorem strip_lower (hi : LateInput ξ t W) (hs : 0.014 * C ≤ 3 * 2 ^ 65 * ∑ u ∈ W, ∑ v ∈ strip u.length, rawTerm t (u ++ v))
    (hl : 149999998 ≤ L) (hH : L + 1957 ≤ clockGamma * (H : ℝ)) (hU : H ≤ U) :
    0.0035 * C ≤ 3 * 2 ^ 65 * ∑ u ∈ W, rawTerm t u * proj 38539885 (groupMass U
      (lateVisits (L - (u.length : ℝ) + L3 * 211308591) 38539885 (H - 211308591)))
      ((bsrc u t).num : ResidueGroup U) := by
  calc
    _ = (1 / 4 : ℝ) * (0.014 * C) := by ring
    _ ≤ 1 / 4 * (3 * 2 ^ 65 * ∑ u ∈ W, ∑ v ∈ strip u.length, rawTerm t (u ++ v)) :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = 3 * 2 ^ 65 * ∑ u ∈ W, 1 / 4 * ∑ v ∈ strip u.length, rawTerm t (u ++ v) := by
      rw [← mul_sum, mul_left_comm]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun u hu => ?_) (by positivity)
      exact Fourth.strip_word (A := strip u.length) hl hH hU
        (hi.shape u hu).2.2.2.1 (fun v hv => strip_mem (T := u.length) (v := v) hv)

theorem finish (ht : 1 ≤ t) (hi : LateInput ξ t W)
    (h : LateState ξ C t 0 W) (hc : 0.0318 ≤ C)
    (hs : 0.014 * C ≤ 3 * 2 ^ 65 * ∑ u ∈ W, ∑ v ∈ strip u.length, rawTerm t (u ++ v))
    (hN : 2 ^ (150000000 : ℕ) * t ≤ N) : Visit 1959 120 N t := by
  have hL : 149999998 ≤ clockLevel N t := by
    have h := late_level_of_ratio (m := 149999998) (d := 150000000) ht hN (by decide)
    exact_mod_cast h
  clear hN
  have hN' : 0 < N := by
    by_contra! hn
    have he : N = 0 := by omega
    norm_num [he,clockLevel,Real.logb] at hL
  obtain ⟨H,hl,hu⟩ := Fourth.reset_horizon hL
  let U := H + lateB (clockLevel N t) H
  have hU : H ≤ U := Nat.le_add_right _ _
  have hB : lateB (clockLevel N t) H ≤ U := Nat.le_add_left _ _
  have hstart : 0.0035 * C ≤ lateScale * ∑ u ∈ W, lateLive t U 0 H (clockLevel N t) u := by
    refine (strip_lower hi hs hL hl hU).trans_eq ?_
    refine congrArg (lateScale * ·) (sum_congr rfl fun u hm => ?_)
    have hd : (lateD 0 : ℝ) = 211308591 := by rw [lateD_zero]; norm_num
    rw [lateLive,lateTest,lateShift,(h.shape u hm).count,hd]
    rfl
  have hg (n : ℕ) : n ≤ lateD n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (lateD_lt n))
  have hb := late_bound_aux ht (by linarith only [hu] :
    clockGamma * (H : ℝ) ≤ clockLevel N t + 70499) hU hB H h
    ((show H ≤ 0+H+3 by omega).trans (hg _))
  rw [lateD_zero] at hb
  apply Fourth.room (k := lateD (0+3)) ht hN' (by linarith only [hL]) hu
  change 0.000004 ≤ lateScale * _
  linarith only [hb,hstart,hc]

end Terminal
#print axioms late_change_slice
#print axioms LateState.advance
#print axioms finish

#print axioms LateShape.offset
#print axioms late_spaced
#print axioms sharp_cost
#print axioms tight_bill
#print axioms LateState.start
#print axioms LateState.next
end CollatzLocal.Narrow.DensityRoute.Port.Restart.Renewal
end

/-! Transport the sharper signed window from generation 101. The comparison
    is relative to C = total 144, whose available floor is .0318. The
    delayed parents through 143 cost at most 1.04 C. Later steps use the
    credited clock with its original .046 normalization. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Restart
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

open Finset CollatzPosDens.Level.FixedTime Five
open CollatzPosDens hiding scale
open Active hiding Seed family Weighted Decreasing Inherited B hist M drops booked total mark clock family_prefix
    family_shape family_head family_sum family_sum_add extendWeight_eq extendWeight_weighted
    extendWeight_inherited inherited_decreasing mem_family weight_tails family_offset one_weighted
    one_inherited B_nonneg M_nonneg drops_nonneg drops_zero booked_nonneg M_le_total total_of_inherited
    descendants_le delay delay_total through_date M_next total_diff hist_nonneg hist_pair hist_pair_sum
    B_hist row_spaced hist_cap M_hist M_next_hist mark_hist booked_zero reset_upper reset_central
    late_input clock_proj mark_as_branches mark_next_le mark_complement clock_next_le mark_window
    clock_scaled
open Fourth (strip)
open Fourth.Smooth (target initial_dates target_test target_step center test gain)
open ForecastSetup (extra)
attribute [local irreducible] family central strip

namespace Marked
variable {A : Finset BWord} {α : BWord → ℝ} {j t : ℕ}

private theorem checks :
    (∀ i < 144, 98 ≤ i → 100 * ForecastPower.y i ≤ 104 * ForecastPower.y 144) ∧
    (∀ i < 144, 101 ≤ i → ForecastLedger.f i ≤ 800000 ∧ lo i + hi i + 1 ≤ 130000) ∧
    Fourth.Smooth.Ledger.past 144 ≤ 22270000000 ∧ 113800000000 ≤ Fourth.Smooth.Ledger.cost 144 ∧
    Fourth.Smooth.Ledger.cost 185 ≤ 118050000000 := by decide +kernel

private theorem fixed_bounds (hl : 101 ≤ j) (hu : j < 144) :
    forecastF j ≤ 0.000001 ∧ Fourth.Smooth.Ledger.fixed j ≤ 0.000001 := by
  obtain ⟨h₁,h₂⟩ := checks.2.1 j hu hl
  have h₁' : (ForecastLedger.f j : ℝ) ≤ 800000 := by exact_mod_cast h₁
  have h₂' : ((window j).card : ℝ) ≤ 130000 := by
    rw [card_window (by omega)]
    exact_mod_cast h₂
  unfold Fourth.Smooth.Ledger.fixed forecastF
  constructor <;> linarith only [h₁',h₂']

private theorem fee {C b f e r : ℝ} (hc : 0.0318 ≤ C) (hb : b ≤ 1.04*C)
    (hf : 0 ≤ f) (hu : f ≤ 0.000001) (hr : 4.4*e + 16*f ≤ r) (he : 0 ≤ e) :
    e * √b + f ≤ (1.31*r + 0.000011) * C := by
  have hc' : 0 ≤ C := by linarith only [hc]
  have hs : √b ≤ 5.764*C := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,hb.trans ?_⟩
    nlinarith only [hc]
  have h₁ := mul_le_mul_of_nonneg_left hs he
  have h₂ := le_mul_of_one_le_right hf (by linarith only [hc] : 1 ≤ 31.5*C)
  linarith only [hc',h₁,h₂,mul_le_mul_of_nonneg_right hu hc',mul_le_mul_of_nonneg_right hr hc']

private theorem fee' {C b f e r : ℝ} (hc : 0.0318 ≤ C) (hb : b ≤ 1.8*C)
    (hf : 0 ≤ f) (hr : 4.4*e + 16*f ≤ r) (he : 0 ≤ e) :
    e * √b + f ≤ 2*r*C := by
  have hc' : 0 ≤ C := by linarith only [hc]
  have hs : √b ≤ 8.8*C := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,hb.trans ?_⟩
    nlinarith only [hc]
  have h₁ := mul_le_mul_of_nonneg_left hs he
  have h₂ := le_mul_of_one_le_right hf (by linarith only [hc] : 1 ≤ 32*C)
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hr hc']

structure State (A : Finset BWord) (α : BWord → ℝ) (t : ℕ) : Prop where
  laws : ForecastLaws A α t
  entry : Lower67 (total A α t)

theorem State.floor (a : State A α t) : 0.0318 ≤ total A α t 144 := by
  obtain ⟨c,hc,hm,_⟩ := a.laws.early.scaled a.entry 144 (by decide) le_rfl
  rw [hm]
  have h : 0.0318 ≤ ForecastPower.lower 144 := by
    norm_num [ForecastPower.lower, ForecastPower.endpoint.1]
  exact h.trans (le_mul_of_one_le_right (by linarith only [h]) hc)

theorem State.parent (a : State A α t) (hl : 101 ≤ j) (hu : j < 144) :
    B A α t j ≤ 1.04 * total A α t 144 := by
  obtain ⟨c,hc,hm,hp⟩ := a.laws.early.scaled a.entry 144 (by decide) le_rfl
  have hd := a.laws.early.delay (j-3) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hd
  have h₀ : (100 : ℝ)*ForecastPower.y (j-3) ≤ 104*ForecastPower.y 144 := by
    exact_mod_cast checks.1 (j-3) (by omega) (by omega)
  rw [hm]
  refine hd.trans ((hp _ (by omega) (by omega)).trans ?_)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hc)
  unfold ForecastPower.lower
  linarith only [h₀]

theorem State.norm (a : State A α t) :
    total A α t 144 + extra (total A α t) ≤ 1.5 * total A α t 144 := by
  unfold extra
  rcases le_total 0 (0.046-total A α t 144) with h|h
  · rw [max_eq_right h]
    linarith only [a.floor]
  rw [max_eq_left h]
  linarith only [a.floor]

theorem State.later (a : State A α t) (hl : 144 ≤ j) (hu : j < 253) :
    B A α t j ≤ 1.8 * total A α t 144 := by
  have h := (a.laws.scalar.later (a.laws.start a.entry) hl hu.le).2
  rw [ForecastLaws.delayed,ite_eq_left (by omega)] at h
  linarith only [h,a.norm]

theorem State.earlier (a : State A α t) :
    0.97 * total A α t 144 ≤ total A α t 101 := by
  have aux (i : ℕ) (hl : 101 ≤ i) (hu : i ≤ 144) :
      total A α t i ≤ total A α t 101 +
      (1.31*Fourth.Smooth.Ledger.scalar i+0.000011*((i:ℝ)-101))*total A α t 144 := by
    induction i, hl using Nat.le_induction with
    | base => norm_num [Fourth.Smooth.Ledger.scalar,Fourth.Smooth.Ledger.endpoints.2.2.1]
    | succ i hi ih =>
      have he := a.laws.early.step i (by omega) hu
      rw [ForecastPower.fixed_eq (Or.inr (by omega))] at he
      have h₀ := fee (r := Fourth.Smooth.Ledger.scalar (i+1) - Fourth.Smooth.Ledger.scalar i) a.floor
        (a.parent hi hu) (forecastF_nonneg i) (fixed_bounds hi hu).1
        (by linarith only [Fourth.Smooth.Ledger.scalar_debit hi hu]) (ForecastPower.coeff_nonneg i)
      rw [Nat.cast_succ]
      linarith only [ih (by omega), (le_abs_self _).trans he, h₀]
  have hc : Fourth.Smooth.Ledger.scalar 144 ≤ 0.02227 := by
    have h : (Fourth.Smooth.Ledger.past 144 : ℝ) ≤ 22270000000 := by exact_mod_cast checks.2.2.1
    unfold Fourth.Smooth.Ledger.scalar
    linarith only [h]
  have he := aux 144 (by decide) le_rfl
  norm_num only [Nat.cast_ofNat] at he
  linarith only [he, a.floor, mul_le_mul_of_nonneg_right hc
    (by linarith only [a.floor] : 0 ≤ total A α t 144)]

private theorem center_row (h : ForecastLaws A α t) (hu : j < 256) (S : ℕ)
    (hS : 1 - waitAvg (curQ j) center S ≤ 1 / 10 ^ 11) :
    residueAvg (curQ j) (fun x => hist A α t j (curQ j) S x * refDensity (curQ j) x) -
    residueAvg (curQ j) (fun x => hist A α t j (curQ j) S x *
      suffixLaw (curQ j) S center x) ≤ 1 / 10 ^ 11 := by
  have hn : ∀ x, hist A α t j (curQ j) S x ≤ 1 := fun x =>
    (hist_cap h.seed h.weighted h.positive hu (cur_le_next hu) S x).trans
      (by norm_num)
  rw [← residueAvg_sub]
  refine le_trans ?_ ((suffixLaw_gap test (curQ j) S).trans_le hS)
  refine residueAvg_mono fun x => ?_
  rw [← mul_sub]
  exact mul_le_of_le_one_left (sub_nonneg.mpr (suffixLaw_le_ref test _ _ _)) (hn x)

private theorem center_at (h : ForecastLaws A α t) (hl : 30 ≤ j) (hu : j < 256)
    (hcard : (window j).card = 37725)
    (hclock : ∀ S ∈ window j, 1 - waitAvg (curQ j) center S ≤ 1 / 10 ^ 11) :
    total A α t j ≤ clock A α t j center + 0.000001 := by
  have he : M A α t j = ∑ S ∈ window j, residueAvg (curQ j) (fun x =>
      hist A α t j (curQ j) S x * refDensity (curQ j) x) := by
    rw [hist_pair_sum h.seed α t hu.le (curQ j) (fun _ => refDensity (curQ j))]
    simp only [M, look_zero hl, value_zero, continuation, mul_assoc]
  have hd := sum_le_sum (fun S hS => center_row h hu S (hclock S hS))
  rw [sum_sub_distrib, ← he, ← mark_hist h.seed α t hu.le center, sum_const, nsmul_eq_mul] at hd
  rw [hcard] at hd
  unfold total clock
  linarith only [hd]

theorem initial (h : ForecastLaws A α t) :
    0.182 * (total A α t 101 - 0.000001) ≤ clock A α t 101 (target 101) := by
  have hcard : (window 101).card = 37725 := by
    rw [card_window (by decide), initial_dates.2.2.1, initial_dates.2.2.2.1]
  have hh := center_at h (by decide : 30 ≤ 101) (by decide) hcard (fun _ hx => Fourth.Smooth.center_loss hx)
  have hz := clock_scaled h.weighted (by decide : 101 ≤ 256)
    (booked_nonneg h.decreasing t (by decide)) (by norm_num : (0.182 : ℝ) ≤ 1)
    test (target_test 101) Fourth.Smooth.gain
  linarith only [hh, hz]

private theorem deletion (h : ForecastLaws A α t) (hl : 101 ≤ j) (hu : j < 185) :
    |clockDeletion A α t j| ≤ forecastF j := by
  have hf : endpointCost j ≤ forecastF j := by
    rcases lt_or_ge j 144 with hj | hj
    · exact (le_add_of_nonneg_left (by positivity)).trans (power_endpoint_le hl hj)
    exact endpointCost_le hj (by omega)
  have hd := (deletion_loss h.seed h.weighted h.positive (by omega) (by omega : j < 256)).trans hf
  simpa only [look_zero (by omega : 30 ≤ j), law_zero, clockDeletion] using hd

private theorem comparison (hp : ForecastPower.Primitive) (h : ForecastLaws A α t)
    (hl : 101 ≤ j) (hu : j < 185) :
    clock A α t j (target j) ≤ clock A α t (j+1) (target (j+1)) +
      (Fourth.Smooth.Ledger.slope j * √(B A α t j) + Fourth.Smooth.Ledger.fixed j) := by
  have hj : j < 256 := by omega
  have ha : ∀ i ∈ window j, ∀ x, 0 ≤ hist A α t j (nextQ j) i x ∧
      hist A α t j (nextQ j) i x ≤ 0.376 := fun i _ x =>
    ⟨hist_nonneg h.weighted hj.le _ _ i x, hist_cap h.seed h.weighted h.positive hj le_rfl i x⟩
  have hh := error_step (δ := clockDeletion A α t j) (r := Fourth.Smooth.Ledger.fixed j)
    (f' := fun i => suffixLaw (nextQ j) i (target (j+1))) (b := 16 / 2 ^ 44)
    (cur_le_next hj) ha (fun i _ => Fourth.Smooth.Ledger.bands hp hl hu i)
    (B_hist h.seed α t hj.le (nextQ j)) rfl rfl (Fourth.Smooth.Ledger.square hl hu)
    (add_le_add le_rfl (deletion h hl hu))
  have htest := target_test (j+1)
  have hn := clock_next_le h.seed h.weighted h.decreasing t (by omega : 30 ≤ j) hj htest
  have ht := clock_proj h.seed α t hj.le (cur_le_next hj) htest
  have h₁ : d j ≤ d (j + 3) := d_le (by omega) (by omega)
  have h₂ := (grid hj).later
  rw [show nextQ j - curQ j = d (j + 4) - d (j + 3) by unfold nextQ curQ; omega,
    ← target_step (by omega : j < 246)] at ht
  unfold clockDeletion at hh
  linarith only [ht, hn, (abs_le.mp hh).1]

theorem State.first_leg (a : State A α t) (hp : ForecastPower.Primitive) :
    clock A α t 101 (target 101) ≤
      clock A α t 185 (target 185) + 0.159 * total A α t 144 := by
  have left (i : ℕ) (hl : 101 ≤ i) (hu : i ≤ 144) :
      clock A α t 101 (target 101) ≤ clock A α t i (target i) +
        (1.31 * Fourth.Smooth.Ledger.charge i + 0.000011 * ((i:ℝ)-101)) * total A α t 144 := by
    induction i, hl using Nat.le_induction with
    | base => norm_num [Fourth.Smooth.Ledger.charge,Fourth.Smooth.Ledger.endpoints.1]
    | succ i hi ih =>
      have he : 0 ≤ Fourth.Smooth.Ledger.slope i := by unfold Fourth.Smooth.Ledger.slope; positivity
      have hf : 0 ≤ Fourth.Smooth.Ledger.fixed i := add_nonneg (by positivity) (forecastF_nonneg i)
      have hr := fee (r := Fourth.Smooth.Ledger.charge (i+1)-Fourth.Smooth.Ledger.charge i) a.floor (a.parent hi hu)
        hf (fixed_bounds hi hu).2 (by linarith only [Fourth.Smooth.Ledger.debit hi (by omega)]) he
      rw [Nat.cast_succ]
      linarith only [ih (by omega), comparison hp a.laws hi (by omega),hr]
  have right (i : ℕ) (hl : 144 ≤ i) (hu : i ≤ 185) :
      clock A α t 144 (target 144) ≤ clock A α t i (target i) +
        2 * (Fourth.Smooth.Ledger.charge i - Fourth.Smooth.Ledger.charge 144) * total A α t 144 := by
    induction i, hl using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      have he : 0 ≤ Fourth.Smooth.Ledger.slope i := by unfold Fourth.Smooth.Ledger.slope; positivity
      have hf : 0 ≤ Fourth.Smooth.Ledger.fixed i := add_nonneg (by positivity) (forecastF_nonneg i)
      have hr := fee' (r := Fourth.Smooth.Ledger.charge (i+1)-Fourth.Smooth.Ledger.charge i) a.floor
        (a.later hi (by omega)) hf (by linarith only [Fourth.Smooth.Ledger.debit (by omega) hu]) he
      linarith only [ih (by omega), comparison hp a.laws (by omega) hu,hr]
  have hc : 0.1138 ≤ Fourth.Smooth.Ledger.charge 144 ∧ Fourth.Smooth.Ledger.charge 185 ≤ 0.11805 := by
    have h₁ : (113800000000 : ℝ) ≤ Fourth.Smooth.Ledger.cost 144 := by exact_mod_cast checks.2.2.2.1
    have h₂ : (Fourth.Smooth.Ledger.cost 185 : ℝ) ≤ 118050000000 := by exact_mod_cast checks.2.2.2.2
    unfold Fourth.Smooth.Ledger.charge
    constructor <;> linarith only [h₁,h₂]
  have h₀ := left 144 (by decide) le_rfl
  norm_num only [Nat.cast_ofNat] at h₀
  have h₁ : 0 ≤ total A α t 144 := by linarith only [a.floor]
  linarith only [h₀,right 185 (by decide) le_rfl,h₁,
    mul_le_mul_of_nonneg_right hc.1 h₁,mul_le_mul_of_nonneg_right hc.2 h₁]

theorem State.last_leg (a : State A α t) :
    clock A α t 185 (target 185) ≤ clock A α t 246 (clockWindow 249882688) +
      0.003 * total A α t 144 := by
  let C := total A α t 144 + extra (total A α t)
  have aux (i : ℕ) (hl : 185 ≤ i) (hu : i ≤ 246) :
      clock A α t 185 (target 185) ≤ clock A α t i (target i) +
        (ClockGrid.spent i - ClockGrid.spent 185) * C := by
    induction i, hl using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      have hc := (a.laws.controls a.entry).step i (by omega) (by omega) _ (target_test (i+1))
      simp only [ForecastSetup.credited, ← target_step (by omega : i < 246), forecastClockCost] at hc
      unfold C at *
      linarith only [ih (by omega),hc]
  have h₀ := aux 246 (by decide) le_rfl
  have hz : target 246 = clockWindow 249882688 := by
    rw [target, show d (246+3) = 249848476 from initial_dates.2.2.2.2.2, Nat.sub_self, waitAvg_zero]
  rw [hz] at h₀
  have hn : 0 ≤ C := by
    unfold C
    exact add_nonneg (by linarith only [a.floor]) (le_max_left _ _)
  have hc : C ≤ 1.5 * total A α t 144 := a.norm
  linarith only [h₀,hc,mul_le_mul_of_nonneg_right Fourth.Smooth.Ledger.tail_cost hn]

theorem State.strip_mass (a : State A α t) (hi : Inherited A α)
    (hp : ForecastPower.Primitive) :
    0.014 * total A α t 144 ≤ 3 * 2 ^ 65 *
      ∑ u ∈ family A 246, ∑ v ∈ strip u.length, rawTerm t (u ++ v) := by
  have hl : 0.014 * total A α t 144 ≤ clock A α t 246 (clockWindow 249882688) := by
    linarith only [a.floor,a.earlier,initial a.laws,a.first_leg hp,a.last_leg]
  have hq : curQ 246 = 38539885 := by decide +kernel
  have hpos : 0 < curQ 246 := by rw [hq]; decide
  rw [clock, booked_zero hi t (by decide), add_zero, mark_window hpos, hq] at hl
  change _ ≤ Active.scale * _
  rw [mul_sum]
  refine hl.trans (sum_le_sum (s := family A 246) fun u hu => ?_)
  rw [strip]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right Active.scale_pos.le (a.laws.weighted 246 (by decide) u hu).2)
    (sum_nonneg fun _ _ => rawTerm_nonneg _ _)

private theorem reset_date {k : ℕ} (hk : k ∈ ({0, 11798941, 26258555, 38539885} : Finset ℕ)) :
    ∃ j, 243 ≤ j ∧ j ≤ 246 ∧ k = d (j + 3) - d 246 := by
  simp only [mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact ⟨243, by decide +kernel⟩
  · exact ⟨244, by decide +kernel⟩
  · exact ⟨245, by decide +kernel⟩
  · exact ⟨246, by decide +kernel⟩

theorem reset_upper (a : State A (fun _ => 1) t)
    {k : ℕ} (hk : k ∈ ({0, 11798941, 26258555, 38539885} : Finset ℕ)) :
    lateScale * ∑ u ∈ family A 246, lateRaw t k u ≤
      1.2 * (total A (fun _ => 1) t 144 + 0.046) := by
  obtain ⟨i, hl, hh, he⟩ := reset_date hk
  have hm := inherited_decreasing (one_inherited A)
  have h := through_date a.laws.seed (one_weighted A) hm t (j := i) (n := 246 - i)
    (by omega) (by omega) (by omega) (by rw [look_zero (by omega)]; exact Nat.zero_le _)
  rw [Nat.add_sub_of_le hh, ← he] at h
  have hs := (a.laws.scalar.later (a.laws.start a.entry) (by omega : 144 ≤ i) (by omega)).1
  have hc : 0 ≤ total A (fun _ => 1) t 144 := by linarith only [a.floor]
  have hx : extra (total A (fun _ => 1) t) ≤ 0.046 :=
    max_le (by norm_num) (sub_le_self _ hc)
  have ht := (a.laws.start a.entry).floor
  have hv := mul_le_mul_of_nonneg_right (ClockGrid.spent_le (by omega : 144 ≤ i) (by omega))
    ((by norm_num : (0 : ℝ) ≤ 0.046).trans ht)
  refine le_trans ?_ ((h.trans (M_le_total hm t (by omega))).trans
    (hs.trans (by linarith only [hc,hv,ht,hx])))
  rw [mul_sum]
  refine sum_le_sum fun u _ => ?_
  change Active.scale * continuation t k u ≤ Active.scale * 1 * continuation t k u
  rw [mul_one]

end Marked

theorem late_visit67 (hprim : ForecastPower.Primitive)
    {A : Finset BWord} {ξ : ℝ} {t N : ℕ}
    (hA : SeedAt ξ A) (hξ : ξ ≤ 3/4) (ht : 1 ≤ t)
    (hl : Lower67 (total A (fun _ => 1) t))
    (hu : Upper67 (total A (fun _ => 1) t) (B A (fun _ => 1) t))
    (hN : 2 ^ (150000000 : ℕ) * t ≤ N) :
    Fourth.Visit 1959 120 N t := by
  have h := forecast_laws67 hprim ⟨ξ,hA⟩ (one_weighted A)
    (inherited_decreasing (one_inherited A)) ht
  have a : Marked.State A (fun _ => 1) t := ⟨h,hl⟩
  have hb : 0 ≤ total A (fun _ => 1) t 144 ∧ total A (fun _ => 1) t 144 ≤ 78 :=
    ⟨by linarith only [a.floor], (h.early.cap hu).anchor⟩
  have hi : LateInput ξ t (family A 246) := by
    refine late_input hA (one_weighted A) (one_inherited A) ?_ ?_
    · intro i h₁ h₂
      have he := (h.scalar.later (h.early.cap hu) (by omega : 144 ≤ i) (by omega)).1
      linarith only [he, ClockGrid.spent_le (by omega : 144 ≤ i) (by omega)]
    exact (by norm_num : (0.004 : ℝ) ≤ 0.006).trans
      (ForecastSetup.restart (h.controls hl) (h.floor hl))
  have hs := Renewal.LateState.start hi hξ hb (fun _ hk => Marked.reset_upper a hk)
  exact Renewal.finish ht hi hs a.floor (a.strip_mass (one_inherited A) hprim) hN

#print axioms Marked.State.parent
#print axioms Marked.State.strip_mass
#print axioms late_visit67
end CollatzLocal.Narrow.DensityRoute.Port.Restart
end
