module

public import Level.Clock.Budget
public import Level.Family.All
public import Level.Family.Columns

/-!
# Both time bounds for the shorter seed

The depth allowance includes the inverse tree used before routing.
The counting step needs a lower and upper height and a convergent
seed with the required mass comparison at the reset.
-/

@[expose] public section
namespace CollatzLocal.Gate.Fine

open Finset CollatzLocal.Five CollatzPosDens.Level.FixedTime

structure Seed (t r k : ℕ) : Prop where
  odd : Odd t
  lo : 861266919 ≤ Real.logb 2 t
  top : t ≤ 2 ^ (863897742 : ℕ) * 1
  steps : r ≤ 43991351
  cost : (k : ℝ) ≤ Real.logb 2 t + 3 * r
  ordinary : collatz^[k] t = 1
  accelerated : collatzAccel^[r] t = 1
  reset : 0.14 ≤ massAt t 96
  prev : massAt t 95 ≤ 2 * massAt t 96

theorem Seed.large {t r k : ℕ} (h : Seed t r k) : 8 ≤ t := by
  have ht : (0 : ℝ) < t := by exact_mod_cast h.odd.pos
  have h8 : (8 : ℝ) ≤ t := by
    apply (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) ht).mp
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
    linarith only [h.lo]
  exact_mod_cast h8

private theorem injective {t r k : ℕ} (hs : Seed t r k) {V : Finset BWord}
    (hV : ∀ v ∈ V, BValid (t : ℚ) v) : Set.InjOn (clockSrc t) (V : Set BWord) := by
  have ht2 : 2 < t := lt_of_lt_of_le (by norm_num) hs.large
  have hper := not_tPeriodic_of_collatzAccel hs.odd ht2 hs.accelerated
  intro u hu v hv he
  have h1 := clockSrc_eq hs.odd.pos (hV u hu)
  have h2 := clockSrc_eq hs.odd.pos (hV v hv)
  rw [he] at h1
  rcases lt_trichotomy u.length v.length with h | h | h
  · exact False.elim (hper (tPeriodic_of_bsrc_eq hs.odd.pos h h1 h2))
  · exact eq_of_bsrc_eq hs.odd.pos h h1 h2
  · exact False.elim (hper (tPeriodic_of_bsrc_eq hs.odd.pos h h2 h1))

private theorem reaches {t r k n : ℕ} (hn : Segment t r n) (hs : Seed t r k) :
    ReachWithin collatz 1 n ⌊(10.42818 : ℝ) * Real.log n⌋₊ ∧
    ReachWithin collatzAccel 1 n ⌊(3.47606 : ℝ) * Real.log n⌋₊ := by
  obtain ⟨ho, B, D, hm, ha, hB, hΔ⟩ := hn
  obtain ⟨hD, htotal⟩ := times ho.pos hs.odd.pos hB hs.cost hΔ
  constructor
  · refine ⟨B + D + k, Nat.le_floor htotal, ?_⟩
    rw [add_comm, Function.iterate_add_apply, hm, hs.ordinary]
  · refine ⟨D + r, Nat.le_floor hD, ?_⟩
    rw [add_comm, Function.iterate_add_apply, ha, hs.accelerated]

theorem big {t N e a d : ℕ}
    (ht : t ≤ 2 ^ a * 1) (hN : 2 ^ e ≤ N) (h : d + a = e) :
    2 ^ d * t ≤ N := by
  subst e
  rw [mul_one] at ht
  rw [pow_add] at hN
  exact le_trans (Nat.mul_le_mul_left _ ht) hN

theorem final_count {t N m c h : ℕ} (hpos : 0 < t)
    (ht : t ≤ 2 ^ m * 1) (he : m + 14 = h)
    (hc : (N : ℝ) / (2 ^ 14 * t) ≤ c) :
    N ≤ 2 ^ h * c := by
  subst h
  have hh := count_scale hpos ht hc
  rw [Nat.cast_one, mul_one] at hh
  exact_mod_cast hh

private theorem for_one {t N d : ℕ}
    (ht : 0 < t) (h : 2 ^ d * t ≤ N) : 0 < N :=
  lt_of_lt_of_le (Nat.mul_pos (Nat.two_pow_pos _) ht) h

private theorem unpack {N t r k : ℕ} {S : ℝ} {v : BWord} (hv : ClockWord N t v)
    (hs : Seed t r k) (hN : 0 < N) (hL : 0.21 * S + 1 ≤ Yv v)
    (hbudget : ∀ P : ℝ, 0.21 * S ≤ P → Budget P (Real.logb 2 t) r
      ((ones v : ℝ) - v.length / 2)) :
    N < 3 * clockSrc t v ∧ clockSrc t v < N ∧ Segment t r (clockSrc t v) := by
  have hsrc := clockSrc_eq hs.odd.pos hv.valid
  have hodd := odd_of_bsrc hs.odd.pos hv.last hsrc
  have hθ : (0 : ℝ) ≤ boff v := by exact_mod_cast boff_nonneg v
  have hw : (0 : ℝ) < bwt v := by exact_mod_cast bwt_pos v
  have ha := affine_identity v (t : ℚ)
  rw [hsrc] at ha
  have he := congrArg (fun x : ℚ => (x : ℝ)) ha
  push_cast at he
  obtain ⟨hl, hu⟩ := hv.weights hN hs.odd.pos
  obtain ⟨h1, h2⟩ := clock_source_band hs.large hw hθ hv.offset he hl hu
  have hid : (clockSrc t v : ℝ) * 3 ^ ones v = (t - (boff v : ℝ)) * 2 ^ v.length := by
    rw [bwt] at he
    push_cast at he
    field_simp at he
    linarith only [he]
  have hlen := clock_length hodd.pos (le_trans (by norm_num) hs.large) hv.offset hid
  refine ⟨h1, h2, hodd, v.length, ones v, collatz_iterate_of_bsrc hs.odd.pos hsrc,
    collatzAccel_iterate_of_bsrc hs.odd hv.last hsrc, hlen, hbudget _ ?_⟩
  unfold Yv at hL
  linarith only [hL, hlen]

theorem count_column {t r k N u j : ℕ} (hs : Seed t r k) (hu : collatzAccel^[j] t = u)
    (hratio : 2 ^ (523385442 : ℕ) * t ≤ N) :
    (N : ℝ) / (2 ^ 14 * t) ≤ (Family.column N u).card := by
  obtain ⟨S, V, hsum, hw⟩ := narrow_words hs.odd.pos hs.reset hs.prev hratio
  have hn : 0 < N := for_one hs.odd.pos hratio
  have hinj := injective (V := V) hs (fun w hv => (hw w hv).1.valid)
  have hc := clock_source_count hs.odd.pos hinj hsum (fun w hv =>
    ((hw w hv).1.weights hn hs.odd.pos).2)
  have hsub : V.image (clockSrc t) ⊆ Family.column N u := by
    intro n hmem
    obtain ⟨w, hv, rfl⟩ := mem_image.mp hmem
    obtain ⟨hword, hY, hr⟩ := hw w hv
    obtain ⟨hl, hi, hsrc⟩ := unpack hword hs hn hY fun _ hP => budget hr hs.lo hs.steps hP
    refine Family.mem_column.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr hi, hl, hsrc.1, reaches hsrc hs⟩, ?_⟩
    obtain ⟨_, _, D, _, hD, _, _⟩ := hsrc
    exact ⟨j + D, by rw [Function.iterate_add_apply, hD, hu]⟩
  exact hc.trans (Nat.cast_le.mpr (card_le_card hsub))

/-- With unequal heights, the reciprocal weights may be kept. -/
theorem family_bound {N j : ℕ} {U : Finset ℕ} {t : ℕ → ℕ}
    (hu : ∀ u ∈ U, collatzAccel^[j] u = 5)
    (hs : ∀ u ∈ U, ∃ r k i, Seed (t u) r k ∧ collatzAccel^[i] (t u) = u)
    (hN : ∀ u ∈ U, 2 ^ (523385442 : ℕ) * t u ≤ N) :
    (N : ℝ) * (∑ u ∈ U, (t u : ℝ)⁻¹) ≤ 2 ^ 14 * (clockBand N).card := by
  refine Family.weighted_columns hu ?_
  intro u h
  obtain ⟨r, k, i, hseed, hi⟩ := hs u h
  have hc := count_column hseed hi (hN u h)
  rw [← div_eq_mul_inv, div_le_iff₀ (by exact_mod_cast hseed.odd.pos : (0 : ℝ) < t u)]
  rw [div_le_iff₀ (by have := hseed.odd.pos; positivity)] at hc
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hc

end CollatzLocal.Gate.Fine
end
