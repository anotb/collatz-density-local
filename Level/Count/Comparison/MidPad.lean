module

public import Level.Count.Main.Count
public import Level.FixedTime.Terminal

/-!
# Two inverse odd departures at a fixed total duration

Choose the duration to put the completed walk in the unit clock interval.
The last gap can be chosen from 1 through 6 modulo 9. Its choice enforces
integrality without changing either the duration or the odd count.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

namespace Mid

variable {x : ℤ} {N t k : ℕ} {u : BWord}

theorem source_unit (hk : 0 < k) (h : 0 < refDensity k (x : ResidueGroup k)) :
    ¬ (3 : ℤ) ∣ x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rintro ⟨c, rfl⟩
  have no (a : ℕ) (z : ResidueGroup m) :
      refStep m a z ≠ ((3 * c : ℤ) : ResidueGroup (m+1)) := by
    intro he
    rw [refStep_eq] at he
    have he' := congrArg (fun y => (2 : ResidueGroup (m+1)) ^ a * y) he
    rw [mul_left_comm, two_pow_mul_inv_two_pow, mul_one] at he'
    have hh := congrArg (residueReduction (show 1 ≤ m+1 by omega)) he'
    have hz : (3 : ResidueGroup 1) = 0 := by decide
    push_cast at hh
    simp only [map_add, map_mul, map_ofNat, map_one, hz, zero_mul, zero_add, mul_zero] at hh
    exact (by decide : (1 : ResidueGroup 1) ≠ 0) hh
  have hz : refLaw (m+1) ((3*c : ℤ) : ResidueGroup (m+1)) = 0 := by
    rw [refLaw_succ_apply]
    push_cast at no
    simp [no]
  rw [refDensity, hz] at h
  simp at h

private theorem pad_residue (hx : ¬ (3 : ℤ) ∣ x) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ 6 ∧ (9 : ℤ) ∣ x - 2 ^ b - 3 := by
  have h : (9 : ℤ) ∣ x - 2 - 3 ∨ (9 : ℤ) ∣ x - 4 - 3 ∨
      (9 : ℤ) ∣ x - 8 - 3 ∨ (9 : ℤ) ∣ x - 16 - 3 ∨
      (9 : ℤ) ∣ x - 32 - 3 ∨ (9 : ℤ) ∣ x - 64 - 3 := by omega
  rcases h with h|h|h|h|h|h
  · exact ⟨1, by decide, by decide, by norm_num; exact h⟩
  · exact ⟨2, by decide, by decide, by norm_num; exact h⟩
  · exact ⟨3, by decide, by decide, by norm_num; exact h⟩
  · exact ⟨4, by decide, by decide, by norm_num; exact h⟩
  · exact ⟨5, by decide, by decide, by norm_num; exact h⟩
  · exact ⟨6, by decide, by decide, by norm_num; exact h⟩

private def gap (a : ℕ) : BWord := List.replicate (a-1) false ++ [true]

private theorem gap_length {a : ℕ} (ha : 1 ≤ a) : (gap a).length = a := by
  simp only [gap, List.length_append, List.length_replicate, List.length_singleton]
  omega

private theorem gap_ones (a : ℕ) : ones (gap a) = 1 := by
  simp [gap, ones, List.count_replicate]

private theorem gap_src {a : ℕ} (ha : 1 ≤ a) (y : ℚ) :
    bsrc (gap a) y = (2 ^ a * y - 1) / 3 := by
  have h (b : ℕ) (z : ℚ) : bsrc (List.replicate b false) z = 2 ^ b * z := by
    induction b generalizing z with
    | zero => simp [bsrc]
    | succ b ih =>
      rw [List.replicate_succ]
      change bsrc (List.replicate b false) (2*z) = _
      rw [ih, pow_succ]
      ring
  rw [gap, bsrc_append, h]
  change (2 * (2 ^ (a - 1) * y) - 1) / 3 = _
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel ha]

theorem pad_exists (hx : ¬ (3 : ℤ) ∣ x) {g : ℕ} (hg : 7 ≤ g) :
    ∃ v : BWord, v.length = g ∧ ones v = 2 ∧ v.getLast? = some true ∧ BValid x v := by
  have hmul : ¬ (3 : ℤ) ∣ 2 ^ g * x := by
    clear hg
    induction g with
    | zero => simpa using hx
    | succ g ih =>
      rw [pow_succ', mul_assoc]
      omega
  obtain ⟨b, hb, hb', z, hz⟩ := pad_residue hmul
  let a := g-b
  have ha : 1 ≤ a := by unfold a; omega
  have hab : b + a = g := by unfold a; omega
  refine ⟨gap a ++ gap b, ?_, ?_, ?_, bvalid_iff_exists_int.mpr ⟨z, ?_⟩⟩
  · rw [List.length_append, gap_length ha, gap_length hb, add_comm, hab]
  · rw [ones_append, gap_ones, gap_ones]
  · exact List.getLast?_eq_some_iff.mpr ⟨gap a ++ List.replicate (b-1) false,
      by rw [List.append_assoc]; rfl⟩
  rw [bsrc_append, gap_src ha, gap_src hb]
  have hz' : (2 : ℚ) ^ g * x - 2 ^ b - 3 = 9 * z := by exact_mod_cast hz
  rw [← hab, pow_add] at hz'
  linear_combination hz' / 9

/-- A crossing has at least four units of height left for the adjustment. -/
structure Crossing (N t : ℕ) (u : BWord) : Prop where
  valid : BValid (t : ℚ) u
  unit : ¬ (3 : ℤ) ∣ (bsrc u t).num
  offset : (boff u : ℝ) ≤ 0.95
  lower : clockLevel N t - 68 ≤ Yv u
  upper : Yv u ≤ clockLevel N t - 4
  cost : 2 * (ones u : ℝ) - u.length ≤ 70495

theorem Crossing.pad (h : Crossing N t u) (hL : 322071 ≤ clockLevel N t) :
    ∃ w : BWord, u <+: w ∧ ClockWord N t w ∧
      2 * (ones w : ℝ) - w.length ≤ 70499 ∧
      (bwt u : ℝ) ≤ 2 ^ 70 * (bwt w : ℝ) := by
  let g := ⌈clockLevel N t - Yv u + 2 * L3⌉₊
  have h₁ : clockLevel N t - Yv u + 2 * L3 ≤ g := Nat.le_ceil _
  have h₂ : (g : ℝ) < clockLevel N t - Yv u + 2 * L3 + 1 :=
    Nat.ceil_lt_add_one (by linarith only [h.upper, one_lt_L3])
  have hg : 7 ≤ g := by
    exact_mod_cast (by linarith only [h₁, h.upper, one_lt_L3, clockGamma_bounds.2,
      show clockGamma = 2-L3 from rfl] : (7 : ℝ) ≤ g)
  have hg' : g ≤ 73 := by
    exact_mod_cast (by linarith only [h₂, h.lower, L3_lt_two] : (g : ℝ) ≤ 73)
  obtain ⟨v,hv,hc,hl,ha⟩ := pad_exists h.unit hg
  refine ⟨u ++ v, List.prefix_append _ _, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [show ((bsrc u t).num : ℚ) = bsrc u t from (Rat.den_eq_one_iff _).mp h.valid] at ha
    simpa using (bvalid_append_iff (n := (t : ℤ)) (u := u) (v := v)).mpr
      ⟨by simpa using h.valid, by simpa using ha⟩
  · rwa [List.getLast?_append_of_ne_nil _ (by intro hv0; simp [hv0] at hl)]
  · have hw : (bwt u : ℝ) * 2 ^ (100 : ℕ) ≤ 1 := by
      rw [← clock_weight_identity u]
      apply mul_le_mul_of_nonneg_left _ (Rat.cast_nonneg.mpr (bwt_pos _).le)
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      linarith only [h.lower, hL]
    have hb : (boff v : ℝ) ≤ 2 ^ (73 : ℕ) := by
      have hh := Rat.cast_le (K := ℝ) |>.mpr (boff_le v)
      push_cast at hh
      rw [hv] at hh
      exact hh.trans ((sub_le_self _ zero_le_one).trans
        ((pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3/2)
          (by norm_num : (3:ℝ)/2 ≤ 2) g).trans (pow_le_pow_right₀ (by norm_num) hg')))
    rw [boff_append, Rat.cast_add, Rat.cast_mul]
    linarith only [h.offset, hw, mul_le_mul_of_nonneg_left hb
      (Rat.cast_nonneg.mpr (bwt_pos u).le)]
  · rw [Yv_append, show Yv v = v.length - (ones v : ℝ) * L3 from rfl, hv, hc]
    push_cast
    linarith only [h₁]
  · rw [Yv_append, show Yv v = v.length - (ones v : ℝ) * L3 from rfl, hv, hc]
    push_cast
    linarith only [h₂]
  · rw [ones_append, List.length_append, hc]
    push_cast
    linarith only [h.cost, Nat.cast_nonneg (α := ℝ) v.length]
  · rw [bwt_append, Rat.cast_mul, mul_left_comm]
    refine le_mul_of_one_le_right (Rat.cast_nonneg.mpr (bwt_pos u).le) ?_
    unfold bwt
    rw [hc, hv]
    push_cast
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
    exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hg').trans (by norm_num)

open Classical in
noncomputable def saved (N t : ℕ) (w : BWord) : ℝ :=
  if Crossing N t w then (bwt w : ℝ) else 0

theorem saved_nonneg (N t : ℕ) (w : BWord) : 0 ≤ saved N t w := by
  unfold saved
  split
  · exact Rat.cast_nonneg.mpr (bwt_pos _).le
  exact le_rfl

/- The extensions stay distinct because their original prefixes are disjoint. -/
open Classical in
theorem saved_bound (hN : 0 < N) (ht : 0 < t) (hL : 322071 ≤ clockLevel N t)
    (bad : ¬ VisitPack N t) {V : Finset BWord} (hp : BPrefixFree V) :
    (∑ w ∈ V, saved N t w) ≤ 2 ^ 70 * (3 / 2 ^ 266) := by
  let A := V.filter (Crossing N t)
  have he : ∀ u ∈ A, ∃ w : BWord, u <+: w ∧ ClockWord N t w ∧
      2 * (ones w : ℝ) - w.length ≤ 70499 ∧
      (bwt u : ℝ) ≤ 2 ^ 70 * (bwt w : ℝ) :=
    fun _ hu => Crossing.pad (mem_filter.mp hu).2 hL
  choose! f hf using he
  have hi : Set.InjOn f (A : Set BWord) := by
    intro a ha b hb hab
    have hu := (hf a ha).1
    have hv := (hf b hb).1
    rw [hab] at hu
    rcases List.prefix_or_prefix_of_prefix hu hv with h|h
    · exact hp a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 h
    exact (hp b (mem_filter.mp hb).1 a (mem_filter.mp ha).1 h).symm
  have hm : (∑ w ∈ A.image f, (bwt w : ℝ)) ≤ 3 / 2 ^ 266 := by
    by_contra! h
    apply bad
    refine ⟨_, h.le, ?_⟩
    intro w hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    obtain ⟨_,hc,hx,_⟩ := hf u hu
    obtain ⟨hl,hh⟩ := hc.weights hN ht
    have ht' : (0 : ℝ) < t := by exact_mod_cast ht
    exact ⟨hc.valid,hc.last,hc.offset,by linarith only [ht',hl],by linarith only [ht',hh],hx⟩
  rw [sum_image hi] at hm
  unfold saved
  rw [← sum_filter]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ 2 ^ 70))
  rw [mul_sum]
  exact sum_le_sum fun u hu => (hf u hu).2.2.2

end Mid
end CollatzLocal.Narrow
end
