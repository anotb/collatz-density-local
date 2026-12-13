module

public import Level.Clock.Kept
public import Level.Family.Words

/-!
# Narrow visits at an arbitrary large ratio
-/

@[expose] public section
namespace CollatzLocal.Gate.Fine

open CollatzLocal.Gate.Smooth (center)
open Finset CollatzPosDens.Level.FixedTime Five Five.LateSchedule Five.LateMoment

variable {N t j : ℕ}

structure Bounds (S Δ : ℝ) : Prop where
  start : 2 ^ 31 ≤ S
  early : S < 2 ^ 57 → 2 * Δ ≤ 145000000 + 8.82 * Real.sqrt S
  short : S < 2 ^ 65 → 2 * Δ ≤ 145000000 + 9.32 * Real.sqrt S
  large : 2 ^ 65 ≤ S → 2 * Δ ≤ 115 * S / Real.sqrt (2 ^ 65)

private theorem short_parent {u : BWord} (hu : u ∈ kept j)
    (hj : (lateLength j : ℝ) < 2 ^ 65) :
    (ones u : ℝ) - (lateLength j : ℝ) / 2 ≤ 54 * 1110000 + (1.26 * root j + 12000000) := by
  have h₁ : allowance ≤ 54 * 1110000 := by
    unfold allowance
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (by norm_num)
  have h₂ : center j u ≤ 1.26 * root j + 12000000 := by
    rcases le_total (2 ^ 40 : ℝ) (lateLength j) with hl | hl
    · exact ((mem_kept.mp hu).2 ⟨hl,hj⟩).trans (min_le_right _ _)
    have hb := excess_zero
      (show (lateLength j : ℝ) ≤ 1.120001 * 2 ^ 40 by linarith only [hl])
      (kept_subset _ hu)
    exact (le_max_left _ _).trans (hb.trans_le (by linarith only [root_pos j]))
  unfold center at h₂
  linarith only [h₁,h₂]

private theorem early_width {S : ℝ} (hs : 0 < S) (hu : S < 2 ^ 57) :
    lateWidth S ≤ 6.3 * Real.sqrt S := by
  have hlog := Real.log_le_log hs hu.le
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have hb : Real.log S ≤ 39.6 := by linarith only [hlog, Real.log_two_lt_d9]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hs.le]
  linarith only [mul_le_mul_of_nonneg_left hb hs.le, hs]

theorem bounds_of_visit {u v : BWord} (hu : u ∈ kept j)
    (h : LateVisit N t (lateLength j) u v)
    (ht : LateTarget (lateLength j) (lateEll N t (lateLength j) (ones u))) :
    Bounds (lateLength j)
      (((ones u : ℝ) - lateLength j / 2) + ((ones v : ℝ) - v.length / 2)) := by
  refine ⟨ht.start, ?_, ?_, (h.ranges ht).large⟩
  · intro hj
    have hp := short_parent hu (by linarith only [hj])
    unfold root at hp
    rw [h.total]
    linarith only [hp, ht.suffix_excess h.horizon, early_width (length_pos j) hj,
      clockGamma_bounds.2]
  intro hj
  have hp := short_parent hu hj
  unfold root at hp
  rw [h.total]
  linarith only [hp, ht.suffix_excess h.horizon, lateWidth_short (length_pos j) hj,
    clockGamma_bounds.2]

theorem narrow_pairs (ht : 1 ≤ t) (hb : 0.14 ≤ massAt t 96)
    (ha : massAt t 95 ≤ 2 * massAt t 96)
    (hL : 0.2243 * (lateLength j : ℝ) ≤ clockLevel N t)
    (hU : clockLevel N t ≤ 0.2517 * lateLength j) :
    ∃ V : Finset (BWord × BWord), (1 / 5000 ≤ ∑ p ∈ V, (bwt p.1 : ℝ) * bwt p.2) ∧
      ∀ p ∈ V, LateVisit N t (lateLength j) p.1 p.2 ∧ p.1 ∈ kept j := by
  obtain ⟨W, hsum, hw⟩ := valid_pairs t (kept j) fun u =>
    visits (lateLength j) (lateEll N t (lateLength j) (ones u))
  refine ⟨W, (visits_lower ht hb ha hL hU).trans_eq hsum.symm, ?_⟩
  intro p hp
  obtain ⟨hu, hv, hvalid⟩ := hw p hp
  obtain ⟨hu', hcounts⟩ := retained_mem.mp (kept_old hu)
  obtain ⟨hlen, _, hoff⟩ := LateSchedule.family_shape hu'
  obtain ⟨_, hhi, he, hlast⟩ := mem_visits.mp hv
  exact ⟨⟨hlen, hcounts, hoff.trans (by norm_num), hvalid, hlast, hhi, he⟩, hu⟩

/-- Each word carries both a location certificate and its excess bound. -/
theorem narrow_words (ht : 1 ≤ t) (hb : 0.14 ≤ massAt t 96)
    (ha : massAt t 95 ≤ 2 * massAt t 96) (hN : 2 ^ (523385442 : ℕ) * t ≤ N) :
    ∃ (S : ℝ) (V : Finset BWord), (1 / 5000 ≤ ∑ v ∈ V, (bwt v : ℝ)) ∧
      ∀ v ∈ V, ClockWord N t v ∧ 0.21 * S + 1 ≤ Yv v ∧
        Bounds S ((ones v : ℝ) - v.length / 2) := by
  obtain ⟨j, hL, hU⟩ := first_level (level_of_ratio ht hN)
  obtain ⟨V, hm, hw⟩ := narrow_pairs ht hb ha hL hU
  have hS := length_min j
  have hS' : (2 : ℝ) ^ 28 ≤ lateLength j := le_trans (by norm_num) hS
  let full : BWord × BWord → BWord := fun p => p.1 ++ p.2
  have hinj : Set.InjOn full (V : Set (BWord × BWord)) := by
    intro p hp q hq he
    have hlen := (hw p hp).1.len.trans (hw q hq).1.len.symm
    obtain ⟨h1, h2⟩ := List.append_inj (show p.1 ++ p.2 = q.1 ++ q.2 from he) hlen
    exact Prod.ext h1 h2
  refine ⟨lateLength j, V.image full, ?_, ?_⟩
  · rw [sum_image hinj]
    simpa only [full, bwt_append, Rat.cast_mul] using hm
  intro w hmem
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hmem
  obtain ⟨h, hk⟩ := hw p hp
  have htar := lateTarget_of_count hS hL hU h.counts.window
  have hc := (h.clockVisit htar).word hS'
  refine ⟨hc, (clock_level_margin hS' hL).trans hc.lo, ?_⟩
  have he : (ones (full p) : ℝ) - (full p).length / 2 =
      ((ones p.1 : ℝ) - lateLength j / 2) + ((ones p.2 : ℝ) - p.2.length / 2) := by
    simp only [full, List.length_append, h.len, ones_append, Nat.cast_add]
    ring
  rw [he]
  exact bounds_of_visit hk h htar

end CollatzLocal.Gate.Fine
end
