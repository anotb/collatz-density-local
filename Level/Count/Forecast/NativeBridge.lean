module

public import Level.Count.Forecast.NativeReceipt
public import Level.Count.Forecast.NativeBound
public import Level.Count.Forecast.NativeClock
public import Level.Count.Forecast.NativeFuture
public import Level.Count.Forecast.NativeSuffix
public import Level.Count.Forecast.NativePrefix
public import Level.Five.FiltersLowWord

/-!
# Coordinates of the tightened real strip

The common denominator is 2⁷⁴ ⋅ 3⁴¹ before multiplying by the grid
spacing. Negative left endpoints contribute zero to the primitive.
-/

@[expose] public section
namespace CollatzLocal.Narrow.NativeSeed

open NativeGrid

noncomputable def left (t c : ℕ) : ℝ :=
  ((59:ℝ)/64 * 2^t - c) / 3^41

noncomputable def right (t c : ℕ) : ℝ :=
  left t c + nativeWidth 41 t

noncomputable def point (a : ℕ) : ℝ := (a : ℝ) / (32768 * unit)

theorem unit_pos : 0 < (unit : ℝ) := by unfold unit; positivity

theorem coord_eq (t c r : ℕ) :
    point (coord t c r) =
      max 0 (left t c + (r : ℝ)/128 * nativeWidth 41 t) := by
  let a := (59 * 2^68 + r) * 2^t
  let b := 2^74 * c
  have he : left t c + (r : ℝ)/128 * nativeWidth 41 t =
      ((a : ℝ) - b) / (unit : ℝ) := by
    unfold left nativeWidth a b unit
    push_cast
    ring
  rw [he, point, coord, Nat.cast_mul]
  change (↑(32768 : ℕ) : ℝ) * ↑(a-b : ℕ) / (32768 * unit) = _
  have hh := unit_pos
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, mul_zero, zero_div, max_eq_left]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr h)) hh.le
  rw [Nat.cast_sub h, max_eq_right
    (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)) hh.le), Nat.cast_ofNat]
  field_simp

private theorem clip_charge (T : NativeTables) (j t : ℕ) {a b : ℝ} (h : a ≤ b) :
    T.charge j t (max 0 a) (max 0 b) = T.charge j t a b := by
  by_cases hb : b ≤ 0
  · rw [max_eq_left (h.trans hb), max_eq_left hb, T.charge_vanish j t h (Or.inl hb),
      NativeTables.charge, intervalIntegral.integral_same]
  rw [max_eq_right (not_le.mp hb).le]
  rcases le_total 0 a with ha | ha
  · rw [max_eq_right ha]
  rw [max_eq_left ha]
  have hh := intervalIntegral.integral_add_adjacent_intervals
    (T.integrable j t a 0) (T.integrable j t 0 b)
  change T.charge j t a 0 + T.charge j t 0 b = T.charge j t a b at hh
  rw [T.charge_vanish _ _ ha (Or.inl le_rfl), zero_add] at hh
  exact hh

noncomputable def net (T : NativeTables) (t a : ℕ) :=
  ∫ y in (0 : ℝ)..point a, T.signed 41 t y

theorem net_bound (T : NativeTables) (t c : ℕ) :
    net T t (coord t c 127) - net T t (coord t c 1) ≤
      NativeReady.credit T 41 t (left t c) (right t c) := by
  have hh := nativeWidth_pos 41 t
  have ha : left t c + (right t c-left t c)/128 ≤ right t c - (right t c-left t c)/128 := by
    unfold right
    linarith
  have hc : point (coord t c 1) = max 0 (left t c + (right t c-left t c)/128) := by
    rw [coord_eq, right, add_sub_cancel_left, Nat.cast_one]
    congr 1
    ring
  have hd : point (coord t c 127) = max 0 (right t c - (right t c-left t c)/128) := by
    rw [coord_eq, right, add_sub_cancel_left, Nat.cast_ofNat]
    congr 1
    ring
  have hle : point (coord t c 1) ≤ point (coord t c 127) := by
    rw [hc,hd]
    exact max_le_max le_rfl ha
  have hi (a b : ℝ) : IntervalIntegrable (T.signed 41 t) MeasureTheory.volume a b :=
    ((T.intF a b).const_mul _).sub ((T.intH a b).const_mul _)
  rw [NativeReady.credit, ← clip_charge T _ _ ha, ← hc, ← hd, net, net]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (point (coord t c 1)))
    (hi _ (point (coord t c 127))), add_sub_cancel_left]
  exact intervalIntegral.integral_mono hle (hi _ _) (T.integrable _ _ _ _) (T.signed_le _ _)

theorem bill_bound {t c b lL lH rL rH : ℕ} {T : NativeTables}
    (hl : net T t (coord t c 1) =
      ((posN 41 t : ℝ) * lL - (negN 41 t : ℝ) * lH) / (denN 41 t * (2 : ℝ) ^ 75 * unit))
    (hr : net T t (coord t c 127) =
      ((posN 41 t : ℝ) * rL - (negN 41 t : ℝ) * rH) / (denN 41 t * (2 : ℝ) ^ 75 * unit))
    (hb : b * 2 ^ (84 + t) * denN 41 t +
        3000000000 * (lL * posN 41 t + rH * negN 41 t) ≤
        3000000000 * (rL * posN 41 t + lH * negN 41 t)) :
    (b : ℝ) / 1000000000 ≤ (3 * 2^65 * 3^41) *
      (NativeReady.credit T 41 t (left t c) (right t c) / 2^t) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (net_bound T t c) (by positivity)) (by positivity))
  rw [hr,hl]
  have hp := denN_pos 41 t
  have hh : (b : ℝ) * 2 ^ (84 + t) * denN 41 t +
      3000000000 * (lL * (posN 41 t : ℝ) + rH * (negN 41 t : ℝ)) ≤
      3000000000 * (rL * (posN 41 t : ℝ) + lH * (negN 41 t : ℝ)) := by
    exact_mod_cast hb
  rw [pow_add] at hh
  rw [← sub_div, unit]
  push_cast
  field_simp
  linarith only [hh]

end CollatzLocal.Narrow.NativeSeed
end

/-!
# From charges at the 41st one to a timed family of 1028-bit heads
-/

@[expose] public section
namespace CollatzLocal.Narrow.NativeSeed

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Fold

noncomputable def law (j t : ℕ) := nativeFuture (1028-t) j

theorem nativeLaw : NativeLaw law where
  nonneg := fun _ _ _ _ => nativeFuture_nonneg (fun _ => nativeSurvival_bounds) _ _ _ _
  step := by
    intro j t a b ht
    unfold law
    rw [show 1028 - t = (1028 - (t+1)) + 1 by omega, nativeFuture_step]
  term := by
    intro j a b hj hk ha hb
    exact (sub_le_sub (nativeJoint_ge hj hk) le_rfl).trans
      (nativeFuture_terminal (fun _ => nativeSurvival_bounds) hk _ ha hb)

noncomputable def ext (u : BWord) : Finset BWord :=
  (allWords (1028-u.length)).filter fun v =>
    ones (u ++ v) ∈ Icc 434 519 ∧
    59 / 64 < (boff (u ++ v) : ℝ) ∧ (boff (u ++ v) : ℝ) ≤ 59 / 64 + 1 / 2 ^ 67

noncomputable def family (S : Seeds) : Finset BWord :=
  ((range total).image (branch S)).biUnion fun u => (ext u).image fun v => u ++ v

variable {S : Seeds} {i : ℕ}

theorem Valid.duration_le (s : Valid S) (hi : i < total) :
    duration S i ≤ nativeCut 41 := by
  have h : nativeCut 41 = 152 := by rw [nativeCut, ← Nat.log2_eq_log_two]; decide +kernel
  exact (s.spec hi).1.trans_eq h.symm

theorem Valid.prep (s : Valid S) : NativePrep (family S) := by
  simp only [NativePrep, family, mem_biUnion, mem_image, mem_range, ext, mem_filter,
    mem_allWords, mem_Icc]
  rintro w ⟨u, ⟨i, hi, rfl⟩, v, ⟨hv, ⟨hc, hd⟩, ha, hb⟩, rfl⟩
  obtain ⟨hl, ho, _, _⟩ := s.word_spec hi
  rw [List.length_append, hv, hl, headResidue_append_low ho.ge, s.residue hi]
  have hh := (s.spec hi).1
  exact ⟨by omega, hc, hd, ha, hb, rfl⟩

private theorem branch_interval {u : BWord} {t c : ℕ} (hl : u.length = t)
    (hd : ones u = 41) (hn : numerator u = c) (v : BWord) :
    (59 / 64 < (boff (u ++ v) : ℝ) ∧
      (boff (u ++ v) : ℝ) ≤ 59 / 64 + 1 / 2 ^ 67) ↔
    (left t c < (boff v : ℝ) ∧
      (boff v : ℝ) ≤ right t c) := by
  have h0 : (c : ℝ) = 2 ^ t * (boff u : ℝ) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (numerator_id u)
    rw [hn,hl] at h
    simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] using h
  have he : (2 : ℝ) ^ t * (boff (u ++ v) : ℝ) =
      c + 3^41 * (boff v : ℝ) := by
    rw [boff_append, Rat.cast_add, Rat.cast_mul, bwt, Rat.cast_div, Rat.cast_pow, Rat.cast_pow,
      Rat.cast_ofNat, Rat.cast_ofNat, hd, hl, mul_add, ← h0,
      ← mul_assoc, mul_div_cancel₀ _ (by positivity)]
  have hp : (0 : ℝ) < 2 ^ t := by positivity
  rw [← mul_lt_mul_iff_right₀ hp, ← mul_le_mul_iff_right₀ hp, he, right, left, nativeWidth]
  constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]

private theorem test_eq (a b c : Prop) [Decidable a] [Decidable b] [Decidable c]
    (h : b ↔ c) (z d : ℝ) :
    (if a ∧ b then z / d else 0) = (if c then (if a then z else 0) else 0) / d := by
  by_cases hc : c <;> by_cases ha : a <;> simp [h, ha, hc]

theorem Valid.ext_sum (s : Valid S) (hi : i < total) :
    (∑ v ∈ ext (branch S i), nativeSurvival (ones (branch S i ++ v)) / 2 ^ 1028) =
      law 41 (duration S i) (left (duration S i) (num S i)) (right (duration S i) (num S i)) /
        2 ^ duration S i := by
  obtain ⟨hl,hd,_,hn⟩ := s.word_spec hi
  have ht := (s.spec hi).1
  rw [law, nativeFuture, nativeAvg, div_div, ← pow_add, Nat.sub_add_cancel (by omega), sum_div,
    ext, hl, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  rw [ones_append, hd, nativeEvent, nativePay]
  exact test_eq (41 + ones v ∈ Icc 434 519) _ _ (branch_interval hl hd hn v) _ _

theorem Valid.income (s : Valid S) {T : NativeTables} (ht : NativeReady T) :
    (∑ i ∈ range total,
      NativeReady.credit T 41 (duration S i)
        (left (duration S i) (num S i)) (right (duration S i) (num S i)) / 2^duration S i) ≤
      bmass (nativeInitial (family S)) := by
  have hf : BPrefixFree ((range total).image (branch S)) := by
    apply seed_prefix_free (k := 41)
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    obtain ⟨_,hd,he,_⟩ := s.word_spec (mem_range.mp hi)
    exact ⟨hd,he⟩
  refine le_trans ?_ (nativeInitial_lower s.prep)
  rw [family, seed_prefix_sum hf ext, sum_image s.injective]
  refine sum_le_sum fun i hi => ?_
  rw [s.ext_sum (mem_range.mp hi)]
  exact div_le_div_of_nonneg_right
    (ht.lower nativeLaw (by decide) (by decide) (s.duration_le (mem_range.mp hi))
      (by rw [right, add_sub_cancel_left])) (by positivity)

end CollatzLocal.Narrow.NativeSeed
end
