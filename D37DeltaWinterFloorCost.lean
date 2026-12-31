module
public import D37DeltaWinterFloorLaw
public import D37DeltaWinterFloor23
public import D37DeltaWinterTiny
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Apply the faster intermediate descent only to the 23-bit interval.
The earlier 37-bit certificate then charges for fewer bits of descent. -/
@[expose] public section
namespace CollatzLocal.WinterFloor
open CollatzPosDens CollatzPosDens.Level.FixedTime Real
open Narrow.DensityRoute.Port.Source Narrow.DensityRoute.Port.Source.LowProof
open ShortAge (count_le pick)
set_option maxHeartbeats 3000000
set_option maxRecDepth 11000

private theorem peel {y m n : ℕ} (hy : 0 < y) (hr : Reaches (tmap y) m)
    (hb : m + y%2 ≤ n) : Reaches y n := by
  obtain ⟨r,hr,he⟩ := hr
  refine ⟨r + J y 1,?_,?_⟩
  · have hh : J y 1 = y%2 := by simp [J]
    omega
  rw [Function.iterate_add_apply,clock hy,Function.iterate_one,he]

theorem one : Reaches 1 0 :=
  ⟨0,le_rfl,by rw [Function.iterate_zero_apply,oddPart_of_odd (by decide : Odd 1)]⟩

theorem counted {y n : ℕ} (hy : 0 < y) (h : count n y ≤ 96) :
    Reaches y (count n y) := by
  induction n generalizing y with
  | zero =>
    by_cases hl : y = 1
    · subst y; exact one
    simp [count,hl] at h
  | succ n ih =>
    by_cases hl : y = 1
    · subst y; rw [count,ite_eq_left rfl]; exact one
    rw [count,ite_eq_right hl,show hop y = tmap y by rfl] at h ⊢
    exact peel hy (ih (t_pos hy) (by omega)) (by omega)

theorem small {y : ℕ} (hy : 0 < y) (hu : y < 2^13) : Reaches y 96 := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    rcases Nat.mod_two_eq_zero_or_one y with he|ho
    · have hlt : tmap y < y := by rw [tmap,ite_eq_left he]; omega
      exact peel hy (ih _ hlt (t_pos hy) (hlt.trans hu)) (by omega)
    obtain ⟨k,rfl⟩ := Nat.odd_iff.mpr ho
    have hb := tiny k (by omega)
    obtain ⟨r,hr,h₁⟩ := counted hy hb
    exact ⟨r,hr.trans hb,h₁⟩
theorem save23 {y i : ℕ} (hy : 0 < y) (hi : 0 < i) (hj : 5 * J y i ≤ 3 * i)
    (high : ∀ s < i, 2^13 ≤ tmap^[s] y) :
    tmap^[i] y < y ∧
      J y i * log 2 + 12.25 * log (tmap^[i] y) ≤ 12.25 * log y := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hs := mul_le_mul_of_nonneg_right
    (show 5 * (J y i : ℝ) ≤ 3 * i by exact_mod_cast hj) hl.le
  have hp := mul_pos (show (0 : ℝ) < i by exact_mod_cast hi) hl
  have hg := segment_log (by decide : 0 < 2 ^ 13) high
  have hu : log 3 + 1 / (3 * ((2 ^ 13 : ℕ) : ℝ)) ≤ (5/3 - 4/49) * log 2 := by
    push_cast
    linarith only [log_three_lt_d9, log_two_gt_d9]
  have rate := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) (J y i))
  refine ⟨?_, by linarith only [hp, hs, hg, rate]⟩
  by_contra! hgt
  have h := log_le_log (show (0 : ℝ) < y by positivity)
    (show (y : ℝ) ≤ tmap^[i] y by exact_mod_cast hgt)
  linarith only [h, hp, hs, hg, rate]


theorem crossing23 {y r i t : ℕ} (hy : 2^13 ≤ y)
    (hi : i ≤ 412) (hj : 5*J y i ≤ 3*i)
    (hs : t ≤ i) (hr : r ≤ 96) :
    ((r + J y t : ℕ) : ℝ) * log 2 ≤ 343 * log 2 + 12.25 * (log y - 13 * log 2) := by
  have hc := count_le y hs
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hb := log_le_log (by positivity : (0 : ℝ) < 2 ^ 13)
    (show (2 : ℝ) ^ 13 ≤ y by exact_mod_cast hy)
  rw [log_pow] at hb
  norm_num at hb
  have hm := mul_le_mul_of_nonneg_right
    (show ((r + J y t : ℕ) : ℝ) ≤ 343 by exact_mod_cast (show r + J y t ≤ 343 by omega)) hl.le
  linarith only [hb,hm]

theorem upper23 (y : ℕ) (hy : 2^13 ≤ y) (hu : y < 2^23) :
    ∃ r : ℕ, collatzAccel^[r] (oddPart y) = 1 ∧
      (r : ℝ) * log 2 ≤ 343 * log 2 + 12.25 * (log y - 13 * log 2) := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    have hy' : 0 < y := by omega
    obtain ⟨i, hi, hk, hj⟩ := block At23.checked hu
    by_cases hlow : ∃ s ≤ i, tmap^[s] y < 2 ^ 13
    · obtain ⟨s, hs, hsmall⟩ := hlow
      obtain ⟨r, hr, he⟩ := small (t_iter_pos hy' s) hsmall
      refine ⟨r + J y s, ?_, crossing23 hy hk hj hs hr⟩
      rw [Function.iterate_add_apply, LowProof.clock hy', he]
    push Not at hlow
    obtain ⟨hlt, hsave⟩ := save23 hy' hi hj (fun s hs => hlow s hs.le)
    obtain ⟨r, he, hr⟩ := ih _ hlt (hlow i le_rfl) (hlt.trans hu)
    refine ⟨r + J y i, ?_, ?_⟩
    · rw [Function.iterate_add_apply, LowProof.clock hy', he]
    rw [Nat.cast_add]
    linarith only [hsave,hr]


theorem small23 {y : ℕ} (hy : 0 < y) (hu : y < 2^23) : Reaches y 465 := by
  rcases lt_or_ge y (2^13) with h|h
  · obtain ⟨i,hi,he⟩ := small hy h
    exact ⟨i,by omega,he⟩
  obtain ⟨r,he,hr⟩ := upper23 y h hu
  have hb := log_le_log (show (0 : ℝ) < y by exact_mod_cast hy)
    (show (y : ℝ) ≤ 2 ^ 23 by exact_mod_cast hu.le)
  rw [log_pow] at hb
  norm_num at hb
  have hmax : (r : ℝ) < 466 := by
    apply (mul_lt_mul_iff_left₀ (log_pos (by norm_num : (1 : ℝ) < 2))).mp
    linarith only [hr,hb,log_two_gt_d9]
  have hn : r < 466 := by exact_mod_cast hmax
  exact ⟨r,by omega,he⟩

theorem save {y i : ℕ} (hy : 0 < y) (hi : 0 < i) (hj : 43 * J y i ≤ 27 * i)
    (high : ∀ s < i, 2^23 ≤ tmap^[s] y) :
    tmap^[i] y < y ∧
      J y i * log 2 + 131.1 * log (tmap^[i] y) ≤ 131.1 * log y := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hs := mul_le_mul_of_nonneg_right
    (show 43 * (J y i : ℝ) ≤ 27 * i by exact_mod_cast hj) hl.le
  have hp := mul_pos (show (0 : ℝ) < i by exact_mod_cast hi) hl
  have hg := segment_log (by decide : 0 < 2 ^ 23) high
  have hu : log 3 + 1 / (3 * ((2 ^ 23 : ℕ) : ℝ)) ≤ (43/27 - 10/1311) * log 2 := by
    push_cast
    linarith only [log_three_lt_d9, log_two_gt_d9]
  have rate := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) (J y i))
  refine ⟨?_, by linarith only [hp, hs, hg, rate]⟩
  by_contra! hgt
  have h := log_le_log (show (0 : ℝ) < y by positivity)
    (show (y : ℝ) ≤ tmap^[i] y by exact_mod_cast hgt)
  linarith only [h, hp, hs, hg, rate]

theorem crossing {y r i s : ℕ} (hy : 2^23 ≤ y)
    (hi : i ≤ 600) (ha : i ≤ 480 ∨ 2^32 ≤ y) (hj : 43*J y i ≤ 27*i)
    (hs : s ≤ i) (hr : r ≤ 465) :
    ((r + J y s : ℕ) : ℝ) * log 2 ≤ 766 * log 2 + 131.1 * (log y - 23 * log 2) := by
  have hc := count_le y hs
  have hl : 0 < log 2 := log_pos (by norm_num)
  rcases ha with h | h
  · have hb := log_le_log (by positivity : (0 : ℝ) < 2 ^ 23)
      (show (2 : ℝ) ^ 23 ≤ y by exact_mod_cast hy)
    rw [log_pow] at hb
    norm_num at hb
    have hm := mul_le_mul_of_nonneg_right
      (show ((r + J y s : ℕ) : ℝ) ≤ 766 by exact_mod_cast (show r + J y s ≤ 766 by omega)) hl.le
    linarith only [hb, hm]
  have hb := log_le_log (by positivity : (0 : ℝ) < 2 ^ 32)
    (show (2 : ℝ) ^ 32 ≤ y by exact_mod_cast h)
  rw [log_pow] at hb
  norm_num at hb
  have hm := mul_le_mul_of_nonneg_right
    (show ((r + J y s : ℕ) : ℝ) ≤ 841 by exact_mod_cast (show r + J y s ≤ 841 by omega)) hl.le
  linarith only [hb, hm, hl]

theorem upper (y : ℕ) (hy : 2^23 ≤ y) (hu : y < 94489280512) :
    ∃ r : ℕ, collatzAccel^[r] (oddPart y) = 1 ∧
      (r : ℝ) * log 2 ≤ 766 * log 2 + 131.1 * (log y - 23 * log 2) := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    have hy' : 0 < y := by omega
    obtain ⟨i, hi, hk, ha, hj⟩ := pick hu
    by_cases hlow : ∃ s ≤ i, tmap^[s] y < 2 ^ 23
    · obtain ⟨s, hs, hsmall⟩ := hlow
      obtain ⟨r, hr, he⟩ := small23 (t_iter_pos hy' s) hsmall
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
    ∃ i ≤ 2529, collatzAccel^[i] z = 1 := by
  have hp : 0 < z := by have := Nat.odd_iff.mp ho; omega
  rcases lt_or_ge z (2^23) with h|h
  · obtain ⟨i,hi,he⟩ := small23 hp h
    rw [oddPart_of_odd ho] at he
    exact ⟨i,by omega,he⟩
  obtain ⟨r,he,hr⟩ := upper z h (hz.trans (by decide))
  have hb := log_le_log (show (0 : ℝ) < z by exact_mod_cast hp)
    (show (z : ℝ) ≤ 3 ^ 23 by exact_mod_cast hz.le)
  rw [log_pow] at hb
  norm_num at hb
  have hmax : (r : ℝ) < 2530 := by
    apply (mul_lt_mul_iff_left₀ (log_pos (by norm_num : (1 : ℝ) < 2))).mp
    linarith only [hr,hb,log_three_lt_d9,log_two_gt_d9]
  have hn : r < 2530 := by exact_mod_cast hmax
  rw [oddPart_of_odd ho] at he
  exact ⟨r,by omega,he⟩


#print axioms small
#print axioms small23
#print axioms low
end CollatzLocal.WinterFloor
end
