module

public import BookingTerminal

/-!
# The longer crossing horizon

Use an allowance of 51999. The first crossing is observed for
ceil((T+52000)/clockGamma) odd departures. The pre-existing word
completion, grouping and density certificates are unchanged.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Wide

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active

open Completion

set_option exponentiation.threshold 2500
variable {N t D : ℕ} {p q v : BWord}

/-- Local conditions at the last doubling before the crossing one. -/
structure Entry (N t : ℕ) (p : BWord) : Prop where
  valid : BValid (t : ℚ) p
  source : clockSrc t p % 3 = 2
  offset : (boff p : ℝ) ≤ 63 / 64
  lower : 16 * (t : ℝ) < canonical p * N
  upper : canonical p * N ≤ 64 * t
  clock : 2 * ones p ≤ p.length + 51999

def Finished (N t : ℕ) (v : BWord) : Prop :=
  BValid (t : ℚ) v ∧ v.getLast? = some true ∧ (boff v : ℝ) ≤ 1 ∧
    (t : ℝ) < (bwt v : ℝ) * N ∧ (bwt v : ℝ) * N ≤ 2.5 * t ∧
    2 * (ones v : ℝ) - v.length ≤ 51998

private theorem Entry.small (h : Entry N t p) (ht : 0 < t) (hN : 2 ^ 1200 * t ≤ N) :
    (bwt p : ℝ) * 8192 ≤ 1 / 64 := by
  have ha : 2 ^ 26 * t ≤ N := (Nat.mul_le_mul_right t
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 26 ≤ 1200))).trans hN
  have hb : (2 : ℝ)^26 * t ≤ N := by exact_mod_cast ha
  have hc := (mul_le_mul_of_nonneg_left hb (canonical_pos p).le).trans h.upper
  rw [canonical] at hc
  apply (mul_le_mul_iff_of_pos_right (Nat.cast_pos.mpr ht : (0 : ℝ) < t)).mp
  linarith only [hc, Nat.cast_nonneg (α := ℝ) t]

private theorem Entry.off (h : Entry N t p) (ht : 0 < t) (hN : 2 ^ 1200 * t ≤ N)
    (hl : v.length ≤ 13) : (boff (p ++ v) : ℝ) ≤ 1 := by
  have hc : (boff v : ℝ) ≤ 8192 := by
    have h₀ := Rat.cast_le (K := ℝ) |>.mpr (boff_le v)
    push_cast at h₀
    exact h₀.trans ((sub_le_self _ zero_le_one).trans
      ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3/2) hl).trans (by norm_num)))
  rw [boff_append, Rat.cast_add, Rat.cast_mul]
  linarith only [h.offset, h.small ht hN, mul_le_mul_of_nonneg_left hc
    (Rat.cast_nonneg.mpr (bwt_pos p).le)]

private theorem Entry.size (h : Entry N t p) :
    320 ≤ 20480 * (t : ℝ) / (canonical p * N) ∧
    20480 * (t : ℝ) / (canonical p * N) < 1280 := by
  have hp : 0 < canonical p * N :=
    lt_of_le_of_lt (by positivity) h.lower
  rw [le_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith only [h.upper, h.lower]

theorem Entry.finish (h : Entry N t p) (ht : 0 < t) (hN : 2 ^ 1200 * t ≤ N) :
    ∃ S : Finset BWord, (573/4096 : ℝ) * canonical p ≤ ∑ v ∈ S, (bwt (p ++ v) : ℝ) ∧
      ∀ v ∈ S, Finished N t (p ++ v) := by
  obtain ⟨S, hm, hs⟩ := supply h.source h.size.1 h.size.2
  refine ⟨S, ?_, ?_⟩
  · have hw (v : BWord) (hv : v ∈ S) := ticket_weight p (hs v hv).2.2.1 (hs v hv).2.2.2.2.1
    have hw' := sum_congr (s₁ := S) rfl hw
    rw [← mul_sum, ← mul_sum] at hw'
    have ha : (573 : ℝ) ≤ ∑ v ∈ S, (ticket v : ℝ) := by exact_mod_cast hm
    linarith only [hw', mul_le_mul_of_nonneg_left ha (canonical_pos p).le]
  intro v hv
  obtain ⟨hv', he, ho, _, hl, hc, h₁, h₂⟩ := hs v hv
  have hp : 0 < canonical p * N := lt_of_le_of_lt (by positivity) h.lower
  rw [le_div_iff₀ hp] at h₁
  rw [div_lt_iff₀ hp] at h₂
  have hw := congrArg (fun x : ℝ => x * N) (ticket_weight p ho hl)

  refine ⟨?_, ?_, h.off ht hN hl, by linarith only [hw, h₂], by linarith only [hw, h₁], ?_⟩
  · rw [BValid, bsrc_append, clockSrc_eq ht h.valid]
    exact hv'
  · exact List.getLast?_append_of_ne_nil p (by intro hz; simp [hz] at he) |>.trans he
  rw [ones_append, List.length_append]
  have hb : 2 * (ones p + ones v) ≤ p.length + v.length + 51998 := by
    have := h.clock
    omega
  have hb' : 2 * ((ones p + ones v : ℕ) : ℝ) ≤ (↑(p.length + v.length : ℕ) : ℝ) + 51998 :=
    by exact_mod_cast hb
  linarith only [hb']

/-- Sum the completed words by their unique entry. -/
theorem visit_of_entries {A : Finset BWord} (ht : 0 < t) (hN : 2 ^ 1200 * t ≤ N)
    (hp : BPrefixFree A) (he : ∀ p ∈ A, Entry N t p)
    (hm : 3 / 2 ^ 120 ≤ (573/4096 : ℝ) * ∑ p ∈ A, canonical p) : Visit 51999 120 N t := by
  classical
  choose! S hs using fun p hp => (he p hp).finish ht hN
  refine ⟨A.biUnion (fun p => (S p).image (fun v => p ++ v)), ?_, ?_⟩
  · rw [seed_prefix_sum hp]
    rw [mul_sum] at hm
    exact hm.trans (sum_le_sum fun p h => (hs p h).1)
  intro w hw
  obtain ⟨p, ha, hm⟩ := mem_biUnion.mp hw
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hm
  obtain ⟨a,b,c,d,e,f⟩ := (hs p ha).2 v hv
  exact ⟨a,b,c,d,e,by rw [show ((51999 : ℕ) : ℝ) - 1 = 51998 by norm_num]; exact f⟩

noncomputable def horizon (N t : ℕ) : ℕ := ⌈(crossingLevel N t + 52000) / clockGamma⌉₊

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

theorem First.excess (h : First N t p) (hL : 0 ≤ crossingLevel N t) :
    2 * ones p ≤ p.length + 51999 := by
  have hu : (horizon N t : ℝ) < (crossingLevel N t + 52000) / clockGamma + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith only [hL]) clockGamma_pos.le)
  have hs : (ones p : ℝ) + 1 ≤ horizon N t := by exact_mod_cast h.stop
  have hb := mul_lt_mul_of_pos_left (hs.trans_lt hu) clockGamma_pos
  simp only [mul_add, mul_div_cancel₀ _ clockGamma_pos.ne', mul_one] at hb
  have ha := h.lower
  rw [Yv, List.length_append, ones_append, show ones [true] = 1 by rfl] at ha
  simp only [List.length_singleton, Nat.cast_add, Nat.cast_one] at ha
  have hc : clockGamma < 1 := by linarith only [clockGamma_bounds.2]
  rw [clockGamma] at hc hb
  have he : 2 * (ones p : ℝ) < p.length + 52000 := by linarith only [ha, hb, hc]
  have he' : 2 * ones p < p.length + 52000 := by exact_mod_cast he
  omega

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
    (hm : 3 / 2 ^ 120 ≤ (573/4096 : ℝ) * ∑ p ∈ A, canonical p) : Visit 51999 120 N t :=
  visit_of_entries ht hN (first_free ht ha) (fun p hp => (ha p hp).entry ht hN) hm

def Bookings (D N t : ℕ) : Prop :=
  ∃ (P : Finset CrossingIndex) (q : CrossingIndex → ℝ) (m : CrossingIndex → ℕ),
    (∀ i ∈ P, First N t i.1) ∧ (∀ i ∈ P, q i ≤ crossingPrice i) ∧
    Accounts D P q m (crossingSource t)

theorem Bookings.visit (h : Bookings D N t) (ha : Approximation D)
    (ht : 0 < t) (hN : 2 ^ 1200 * t ≤ N) : Visit 51999 120 N t := by
  obtain ⟨P, q, m, hp, hq, hm⟩ := h
  refine visit_of_first (A := P.image Prod.fst) ht hN ?_ ?_
  · intro p h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    exact hp i hi
  have hb := (hm.mass ha).trans (mul_le_mul_of_nonneg_right (grouped_price hq) (by norm_num))
  linarith only [hb]

#print axioms Entry.finish
#print axioms first_free
#print axioms Bookings.visit

end CollatzLocal.Narrow.Fourth.Wide
end
