module

public import FourthFinish
public import Level.FixedTime.Terminal

/-!
# The first crossing after the entrance

The observation starts after 2044 odd departures. Take the least legal
exponent crossing the level. Its overshoot is strictly less than two.
Removing its final one produces a prefix-free family, even across
different generations and at the last odd departure of a forecast.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth

open Finset CollatzPosDens.Level.FixedTime Five

set_option exponentiation.threshold 2500

variable {N t : ℕ} {p q : BWord}

noncomputable def crossingLevel (N t : ℕ) : ℝ := Real.logb 2 ((N : ℝ)/t) - 6
noncomputable def horizon (N t : ℕ) : ℕ := ⌈(crossingLevel N t + 1960) / clockGamma⌉₊

/-- The canonical crossing is p followed by a single one. -/
structure First (N t : ℕ) (p : BWord) : Prop where
  legal : BValid (t : ℚ) (p ++ [true])
  offset : (boff p : ℝ) ≤ 63 / 64
  start : 2044 ≤ ones p
  stop : ones p + 1 ≤ horizon N t
  before : ∀ w, w <+: p → w.getLast? = some true → 2044 < ones w → Yv w < crossingLevel N t
  lower : crossingLevel N t ≤ Yv (p ++ [true])
  upper : Yv (p ++ [true]) < crossingLevel N t + 2

theorem First.source (h : First N t p) (ht : 0 < t) :
    BValid (t : ℚ) p ∧ clockSrc t p % 3 = 2 := by
  have hw := (bvalid_append_iff (n := (t : ℤ)) (u := p) (v := [true])).mp
    (by simpa using h.legal)
  push_cast at hw
  rw [clockSrc_eq ht hw.1] at hw
  obtain ⟨x, hx⟩ := bvalid_iff_exists_int.mp hw.2
  change (2 * (clockSrc t p : ℚ) - 1) / 3 = x at hx
  have hx' : (2 : ℤ) * clockSrc t p - 1 = x * 3 := by
    exact_mod_cast (div_eq_iff (by norm_num : (3 : ℚ) ≠ 0)).mp hx
  exact ⟨hw.1, by omega⟩

theorem crossing_nonneg (ht : 0 < t) (hN : 2 ^ 1200 * t ≤ N) :
    0 ≤ crossingLevel N t := by
  have ha : 2 ^ 6 * t ≤ N := (Nat.mul_le_mul_right t
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 6 ≤ 1200))).trans hN
  have hb : (2 : ℝ)^6 ≤ (N : ℝ)/t :=
    (le_div_iff₀ (Nat.cast_pos.mpr ht : (0 : ℝ) < t)).mpr (by exact_mod_cast ha)
  have hc := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hb
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hc
  push_cast at hc
  exact sub_nonneg.mpr hc

theorem First.excess (h : First N t p) (hL : 0 ≤ crossingLevel N t) :
    2 * ones p ≤ p.length + 1959 := by
  have hu : (horizon N t : ℝ) < (crossingLevel N t + 1960) / clockGamma + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith only [hL]) clockGamma_pos.le)
  have hs : (ones p : ℝ) + 1 ≤ horizon N t := by exact_mod_cast h.stop
  have hb := mul_lt_mul_of_pos_left (hs.trans_lt hu) clockGamma_pos
  simp only [mul_add, mul_div_cancel₀ _ clockGamma_pos.ne', mul_one] at hb
  have ha := h.lower
  rw [Yv, List.length_append, ones_append, show ones [true] = 1 by rfl] at ha
  simp only [List.length_singleton, Nat.cast_add, Nat.cast_one] at ha
  have hc : clockGamma < 1 := by linarith only [clockGamma_bounds.2]
  rw [clockGamma] at hc hb
  have he : 2 * (ones p : ℝ) < p.length + 1960 := by linarith only [ha, hb, hc]
  have he' : 2 * ones p < p.length + 1960 := by exact_mod_cast he
  omega

theorem canonical_eq (p : BWord) : canonical p = (bwt (p ++ [true]) : ℝ) := by
  have he : bwt [true] = 3 / 2 := by norm_num [bwt, ones]
  rw [canonical, bwt_append, he]
  push_cast
  rfl

theorem First.scale (h : First N t p) (ht : 0 < t) (hN : 0 < N) :
    16 * (t : ℝ) < canonical p * N ∧ canonical p * N ≤ 64 * t := by
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hw : canonical p * 2 ^ Yv (p ++ [true]) = 1 := by
    rw [canonical_eq, clock_weight_identity]
  have hp : (2 : ℝ) ^ crossingLevel N t = (N : ℝ)/t/64 := by
    rw [crossingLevel, Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
    norm_num
  have h₁ := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h.lower)
    (canonical_pos p).le
  have h₂ := mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h.upper)
    (canonical_pos p)
  rw [hp, hw] at h₁
  rw [hw, Real.rpow_add (by norm_num : (0 : ℝ) < 2), hp] at h₂
  norm_num at h₂
  field_simp at h₁ h₂
  constructor <;> linarith only [h₁,h₂]

theorem First.entry (h : First N t p) (ht : 0 < t) (hN : 2 ^ 1200 * t ≤ N) : Entry N t p :=
  let hs := h.source ht
  let hw := h.scale ht ((Nat.mul_pos (Nat.two_pow_pos _) ht).trans_le hN)
  ⟨hs.1, hs.2, h.offset, hw.1, hw.2, h.excess (crossing_nonneg ht hN)⟩

private theorem first_one {w : BWord} (h : true ∈ w) :
    ∃ r, r <+: w ∧ r.getLast? = some true ∧ ones r = 1 := by
  induction w with
  | nil => simp at h
  | cons b w ih =>
    cases b
    · obtain ⟨r, hr, he, ho⟩ := ih (by simpa using h)
      refine ⟨false :: r, (List.prefix_cons_inj false).mpr hr, ?_, by simp [ones] at ho ⊢; exact ho⟩
      obtain ⟨s, rfl⟩ := List.getLast?_eq_some_iff.mp he
      exact List.getLast?_eq_some_iff.mpr ⟨false :: s, rfl⟩
    exact ⟨[true], ⟨w, rfl⟩, rfl, rfl⟩

private theorem First.unique (h : First N t p) (h' : First N t q) (ht : 0 < t)
    (hp : p <+: q) : p = q := by
  obtain ⟨w, rfl⟩ := hp
  by_cases hmem : true ∈ w
  · obtain ⟨r, ⟨u, rfl⟩, he, ho⟩ := first_one hmem
    have hn : r ≠ [] := by rintro rfl; simp at he
    have h₁ : p ++ r <+: p ++ (r ++ u) := ⟨u, List.append_assoc _ _ _⟩
    have h₂ : (p ++ r).getLast? = some true := (List.getLast?_append_of_ne_nil p hn).trans he
    have h₃ : 2044 < ones (p ++ r) := by rw [ones_append, ho]; exact Nat.lt_succ_of_le h.start
    have ha := h'.before _ h₁ h₂ h₃
    have hb := h.lower
    rw [Yv_append, show Yv r = r.length - (ones r : ℝ) * L3 by rfl, ho] at ha
    rw [Yv_append, show Yv [true] = ([true].length : ℝ) - (ones [true] : ℝ) * L3 by rfl, show ones [true] = 1 by rfl] at hb
    have hc : (1 : ℝ) ≤ r.length := by exact_mod_cast List.length_pos_iff.mpr hn
    simp only [List.length_singleton, Nat.cast_one] at ha hb
    linarith only [ha, hb, hc]
  have ho : ones w = 0 := List.count_eq_zero_of_not_mem hmem
  have ha := h'.upper
  have hb := h.lower
  rw [Yv_append, Yv_append, show Yv w = w.length - (ones w : ℝ) * L3 by rfl, ho, Nat.cast_zero, zero_mul, sub_zero] at ha
  rw [Yv_append] at hb
  have hl : w.length < 2 := by exact_mod_cast (show (w.length : ℝ) < 2 by linarith only [ha,hb])
  rcases w with _|⟨b,w⟩
  · simp
  have hw : w = [] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at hl; omega)
  have hf : b = false := by cases b <;> simp_all only [List.mem_cons, true_or, not_true_eq_false]
  subst w b
  have hs := h.source ht
  have hs' := h'.source ht
  have he : (clockSrc t (p ++ [false]) : ℚ) = 2 * (clockSrc t p : ℚ) := by
    rw [← clockSrc_eq ht hs'.1, bsrc_append, clockSrc_eq ht hs.1]
    rfl
  have he' : clockSrc t (p ++ [false]) = 2 * clockSrc t p := by exact_mod_cast he
  omega

theorem first_free {A : Finset BWord} (ht : 0 < t) (ha : ∀ p ∈ A, First N t p) :
    BPrefixFree A := fun _ hu _ hv => (ha _ hu).unique (ha _ hv) ht

theorem visit_of_first {A : Finset BWord} (ht : 0 < t) (hN : 2 ^ 1200 * t ≤ N)
    (ha : ∀ p ∈ A, First N t p)
    (hm : 3 / 2 ^ 120 ≤ (573/4096 : ℝ) * ∑ p ∈ A, canonical p) : Visit 1959 120 N t :=
  visit_of_entries ht hN (first_free ht ha) (fun p hp => (ha p hp).entry ht hN) hm

#print axioms First.entry
#print axioms first_free
#print axioms visit_of_first

end CollatzLocal.Narrow.Fourth
end



