module

public import Level.Count.Forecast.NativeClockDefs
public import Mathlib.Tactic

/-!
# Terminal prices for the two profiles

For a nonnegative first density F and a second density H ≥ F/2,
split F into the lower component (3F/2−H)₊ and the remainder.
The two prices use only their separate integrated masses.
-/

@[expose] public section
namespace CollatzLocal.Narrow.NativeGrid

def posN (j t : ℕ) := 563 * 497 ^ j * (10000000 * 10451048) ^ t
def negN (j t : ℕ) := 425 * 545 ^ j * (10000000 * 9966654) ^ t
def denN (j t : ℕ) := 1000 * 500 ^ j * (9966654 * 10451048) ^ t

noncomputable def posR (j t : ℕ) : ℝ :=
  563 / 1000 * (497 / 500) ^ j * (10000000 / 9966654) ^ t

noncomputable def negR (j t : ℕ) : ℝ :=
  425 / 1000 * (109 / 100) ^ j * (10000000 / 10451048) ^ t

theorem denN_pos (j t : ℕ) : 0 < (denN j t : ℝ) := by
  unfold denN
  positivity

theorem posR_eq (j t : ℕ) : posR j t = (posN j t : ℝ) / denN j t := by
  unfold posR posN denN
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_pow, mul_pow]
  field_simp <;> ring

theorem negR_eq (j t : ℕ) : negR j t = (negN j t : ℝ) / denN j t := by
  unfold negR negN denN
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_pow, mul_pow,
    show (545 : ℝ) = 109 * 5 by norm_num, show (500 : ℝ) = 100 * 5 by norm_num]
  field_simp <;> ring

def costN (j t : ℕ) :=
  512 * (2 * posN j t - negN j t) + 489 * (2 * posN j t - 3 * negN j t)

noncomputable def costR (j t : ℕ) : ℝ :=
  (512 * max 0 (2 * posR j t - negR j t) + 489 * max 0 (2 * posR j t - 3 * negR j t)) / 2000

private theorem cut_sub (a b : ℕ) {d : ℝ} (hd : 0 < d) :
    max 0 ((a : ℝ) / d - b / d) = ((a-b : ℕ) : ℝ) / d := by
  rcases le_total a b with hab | hab
  · rw [Nat.sub_eq_zero_of_le hab, Nat.cast_zero, zero_div, max_eq_left]
    exact sub_nonpos.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) hd.le)
  rw [Nat.cast_sub hab, ← sub_div, max_eq_right]
  exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hab)) hd.le

theorem costR_eq (j t : ℕ) : costR j t = (costN j t : ℝ) / (2000 * denN j t) := by
  have hh := cut_sub (2 * posN j t) (negN j t) (denN_pos j t)
  have hk := cut_sub (2 * posN j t) (3 * negN j t) (denN_pos j t)
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] at hh
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc,
    Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] at hk
  rw [costR, posR_eq, negR_eq, hh, hk, costN, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_ofNat]
  ring

def affordable (j : ℕ) : Bool :=
  let t := 88 + Nat.log2 (3 ^ j)
  decide (100000 * costN j t ≤ (nativeFloor j - 50) * (2000 * denN j t))

def bills : ℕ → Bool
  | 0 => true
  | i+1 => affordable (41+i) && bills i

private theorem read_bills {m j : ℕ} (hs : bills m = true) (hl : 41 ≤ j) (hr : j < 41 + m) :
    affordable j = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [bills, Bool.and_eq_true] at hs
    by_cases h : j = 41 + m
    · rw [h]; exact hs.1
    exact ih hs.2 (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
-- Check every terminal price by integer powers at the full denominator.
theorem bills_checked : bills 360 = true := by decide +kernel

theorem terminal_cost {j : ℕ} (hl : 41 ≤ j) (hr : j ≤ 400) :
    costR j (nativeCut j) ≤ max 0 ((nativeFloor j : ℝ) / 100000 - 1/2000) := by
  have h := read_bills bills_checked hl (by omega)
  simp only [affordable, Nat.log2_eq_log_two, decide_eq_true_eq] at h
  have he := cut_sub (nativeFloor j) 50 (show (0 : ℝ) < 100000 by norm_num)
  rw [show (↑(50 : ℕ) : ℝ) / 100000 = 1/2000 by norm_num] at he
  rw [costR_eq, he, div_le_div_iff₀ (mul_pos (by norm_num) (denN_pos _ _)) (by norm_num),
    mul_comm _ (100000 : ℝ)]
  unfold nativeCut
  exact_mod_cast h

theorem exhausted {t : ℕ} (ht : t ≤ nativeCut 400) : 2 * posR 400 t ≤ negR 400 t := by
  have h0 : 2 * posN 400 721 ≤ negN 400 721 := by decide +kernel
  have hb : t ≤ 721 := by
    have h : nativeCut 400 = 721 := by
      rw [nativeCut, ← Nat.log2_eq_log_two]; decide +kernel
    exact ht.trans_eq h
  have h1 : 2 * posR 400 721 ≤ negR 400 721 := by
    rw [posR_eq, negR_eq, ← mul_div_assoc, div_le_div_iff_of_pos_right (denN_pos _ _)]
    exact_mod_cast h0
  refine le_trans ?_ (h1.trans ?_)
  · unfold posR
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) hb) (by positivity)) (by norm_num)
  · unfold negR
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num)
      (by norm_num) hb) (by positivity)

end CollatzLocal.Narrow.NativeGrid
end
