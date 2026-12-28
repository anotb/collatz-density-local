module
public import D37LowFloor
public import D37ShortAgeBase
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A sharper odd-departure clock on the existing parity certificate.
Above 8192 the charge for a completed block is at most 132.1 per
binary logarithm. On entering the base interval, charge the odd count
up to that entry, using the shorter certificate below 2^32. -/
@[expose] public section
namespace CollatzLocal.ShortAge
open CollatzPosDens CollatzPosDens.Level.FixedTime Real
open Narrow.DensityRoute.Port.Source Narrow.DensityRoute.Port.Source.LowProof

set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

theorem count_le (y : ℕ) {i s : ℕ} (h : s ≤ i) : J y s ≤ J y i := by
  induction i, h using Nat.le_induction with
  | base => exact le_rfl
  | succ i _ ih => rw [J_succ]; omega

theorem save {y i : ℕ} (hy : 0 < y) (hi : 0 < i) (hj : 43 * J y i ≤ 27 * i)
    (high : ∀ s < i, 2^13 ≤ tmap^[s] y) :
    tmap^[i] y < y ∧
      J y i * log 2 + 132.1 * log (tmap^[i] y) ≤ 132.1 * log y := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hs := mul_le_mul_of_nonneg_right
    (show 43 * (J y i : ℝ) ≤ 27 * i by exact_mod_cast hj) hl.le
  have hp := mul_pos (show (0 : ℝ) < i by exact_mod_cast hi) hl
  have hg := segment_log (by decide : 0 < 2 ^ 13) high
  have hu : log 3 + 1 / (3 * ((2 ^ 13 : ℕ) : ℝ)) ≤ (43/27 - 10/1321) * log 2 := by
    push_cast
    linarith only [log_three_lt_d9, log_two_gt_d9]
  have rate := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) (J y i))
  refine ⟨?_, by linarith only [hp, hs, hg, rate]⟩
  by_contra! hgt
  have h := log_le_log (show (0 : ℝ) < y by positivity)
    (show (y : ℝ) ≤ tmap^[i] y by exact_mod_cast hgt)
  linarith only [h, hp, hs, hg, rate]

theorem pick {y : ℕ} (hu : y < 94489280512) :
    ∃ i, 0 < i ∧ i ≤ 600 ∧ (i ≤ 480 ∨ 2^32 ≤ y) ∧ 43 * J y i ≤ 27*i := by
  rcases lt_or_ge y (2^32) with h | h
  · obtain ⟨i,hi,hk,hj⟩ := block32 h
    exact ⟨i,hi,by omega,.inl hk,hj⟩
  obtain ⟨i,hi,hk,hj⟩ := Small.block LowCheck.empty37 hu
  exact ⟨i,hi,hk,.inr h,hj⟩

theorem crossing {y r i s : ℕ} (hy : 2^13 ≤ y)
    (hi : i ≤ 600) (ha : i ≤ 480 ∨ 2^32 ≤ y) (hj : 43*J y i ≤ 27*i)
    (hs : s ≤ i) (hr : r ≤ 259) :
    ((r + J y s : ℕ) : ℝ) * log 2 ≤ 560 * log 2 + 132.1 * (log y - 13 * log 2) := by
  have hc := count_le y hs
  have hl : 0 < log 2 := log_pos (by norm_num)
  rcases ha with h | h
  · have hb := log_le_log (by positivity : (0 : ℝ) < 2 ^ 13)
      (show (2 : ℝ) ^ 13 ≤ y by exact_mod_cast hy)
    rw [log_pow] at hb
    norm_num at hb
    have hm := mul_le_mul_of_nonneg_right
      (show ((r + J y s : ℕ) : ℝ) ≤ 560 by exact_mod_cast (show r + J y s ≤ 560 by omega)) hl.le
    linarith only [hb, hm]
  have hb := log_le_log (by positivity : (0 : ℝ) < 2 ^ 32)
    (show (2 : ℝ) ^ 32 ≤ y by exact_mod_cast h)
  rw [log_pow] at hb
  norm_num at hb
  have hm := mul_le_mul_of_nonneg_right
    (show ((r + J y s : ℕ) : ℝ) ≤ 635 by exact_mod_cast (show r + J y s ≤ 635 by omega)) hl.le
  linarith only [hb, hm, hl]

theorem upper (y : ℕ) (hy : 2^13 ≤ y) (hu : y < 94489280512) :
    ∃ r : ℕ, collatzAccel^[r] (oddPart y) = 1 ∧
      (r : ℝ) * log 2 ≤ 560 * log 2 + 132.1 * (log y - 13 * log 2) := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    have hy' : 0 < y := by omega
    obtain ⟨i, hi, hk, ha, hj⟩ := pick hu
    by_cases hlow : ∃ s ≤ i, tmap^[s] y < 2 ^ 13
    · obtain ⟨s, hs, hsmall⟩ := hlow
      obtain ⟨r, hr, he⟩ := small (t_iter_pos hy' s) hsmall
      refine ⟨r + J y s, ?_, crossing hy hk ha hj hs hr⟩
      rw [Function.iterate_add_apply, LowProof.clock hy', he]
    push Not at hlow
    obtain ⟨hlt, hsave⟩ := save hy' hi hj (fun s hs => hlow s hs.le)
    obtain ⟨r, he, hr⟩ := ih _ hlt (hlow i le_rfl) (hlt.trans hu)
    refine ⟨r + J y i, ?_, ?_⟩
    · rw [Function.iterate_add_apply, LowProof.clock hy', he]
    rw [Nat.cast_add]
    linarith only [hsave,hr]

theorem low (z : ℕ) (ho : Odd z) (hz : z < 3^23) :
    ∃ i ≤ 3658, collatzAccel^[i] z = 1 := by
  have hp : 0 < z := by have := Nat.odd_iff.mp ho; omega
  rcases lt_or_ge z (2^13) with h|h
  · obtain ⟨i,hi,he⟩ := small hp h
    rw [oddPart_of_odd ho] at he
    exact ⟨i,by omega,he⟩
  obtain ⟨r,he,hr⟩ := upper z h (hz.trans (by decide))
  have hb := log_le_log (show (0 : ℝ) < z by exact_mod_cast hp)
    (show (z : ℝ) ≤ 3 ^ 23 by exact_mod_cast hz.le)
  rw [log_pow] at hb
  norm_num at hb
  have hmax : (r : ℝ) < 3659 := by
    apply (mul_lt_mul_iff_left₀ (log_pos (by norm_num : (1 : ℝ) < 2))).mp
    linarith only [hr,hb,log_three_lt_d9,log_two_gt_d9]
  have hn : r < 3659 := by exact_mod_cast hmax
  rw [oddPart_of_odd ho] at he
  exact ⟨r,by omega,he⟩

#print axioms save
#print axioms crossing
#print axioms upper
#print axioms low
end CollatzLocal.ShortAge
end
