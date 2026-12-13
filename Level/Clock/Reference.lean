module

public import Level.Family.Signed
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A shorter reference prefix for signed tests

At length S from 2^46 to 2^65, use a previous length in [S/18,S/16]
to choose how many digits to retain. Only the prefix changes. The mass,
the two complete blocks and the Fourier estimates stay at the current scale.
-/

@[expose] public section
namespace CollatzLocal.Gate.Fine

open CollatzLocal.Five LateMoment LateSchedule LatePrices
open Real

variable {i j : ℕ} {b : ℝ}

structure Prefix (i j : ℕ) : Prop where
  large : (2 : ℝ) ^ 46 ≤ lateLength j
  top : (lateLength j : ℝ) < 2 ^ 65
  lo : (lateLength j : ℝ) ≤ 18 * lateLength i
  hi : 16 * (lateLength i : ℝ) ≤ lateLength j

theorem prefix_exists (hl : (2 : ℝ) ^ 46 ≤ lateLength j)
    (ht : (lateLength j : ℝ) < 2 ^ 65) : ∃ i, Prefix i j := by
  classical
  have h : ∃ i, (lateLength j : ℝ) ≤ 18 * lateLength i :=
    ⟨j, by linarith only [hl]⟩
  refine ⟨Nat.find h, hl, ht, Nat.find_spec h, ?_⟩
  cases he : Nat.find h with
  | zero =>
    have hz : (lateLength 0 : ℝ) ≤ 1.120001 * 2 ^ 31 := Entry.reset_real.2.1
    linarith only [hl, hz]
  | succ i =>
    have he' := Nat.find_min h (show i < Nat.find h by omega)
    linarith only [he', (late_bounds i).2.2, length_pos i]

theorem Prefix.mid (h : Prefix i j) : Middle i :=
  ⟨by linarith only [h.large, h.lo], by linarith only [h.hi, h.top]⟩

theorem Prefix.current (h : Prefix i j) : Middle j :=
  ⟨by linarith only [h.large], h.top⟩

theorem Prefix.le (h : Prefix i j) : (lateLength i : ℝ) ≤ lateLength j :=
  by linarith only [h.hi, length_pos i]

theorem Prefix.trits (h : Prefix i j) : kM i ≤ kM j :=
  Nat.ceil_mono (div_le_div_of_nonneg_right h.le (by norm_num))

theorem Prefix.bits (h : Prefix i j) : lowHead i ≤ lowHead j :=
  Nat.mul_le_mul_left 2 (Nat.add_le_add h.trits
    (Nat.floor_mono (div_le_div_of_nonneg_right (sqrt_le_sqrt h.le) (by norm_num))))

theorem Prefix.radius (h : Prefix i j) :
    √(lateLength i : ℝ) / 32 ≤ √(lateLength j : ℝ) / 128 := by
  have hx : 4 * √(lateLength i : ℝ) ≤ √(lateLength j : ℝ) := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [mul_pow, sq_sqrt (length_pos i).le, sq_sqrt (length_pos j).le]
    linarith only [h.hi]
  linarith only [hx]

theorem Prefix.columns (pr : Prefix i j) (hb : 0.14 ≤ b) :
    Columns j (kM i) b 0.000002 0.000131 := by
  let y : ℝ := lateLength j / 2 ^ 46
  have hy : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ) < 2 ^ 46)).mpr pr.large
  have hb' := b_pos hb
  have hlog : log (lateLength j) ≤ 46 := by
    have h := log_le_log (length_pos j) pr.top.le
    rw [log_pow] at h
    push_cast at h
    linarith only [h, log_two_lt_d9]
  have hs : √(lateLength j : ℝ) ≤ 8388608 * y := by
    apply le_of_sq_le_sq _ (by linarith only [hy])
    rw [sq_sqrt (length_pos j).le, mul_pow]
    have he : (lateLength j : ℝ) = 2 ^ 46 * y := by unfold y; ring
    linarith only [he, sq_nonneg (y - 1), hy]
  have hc : (59000000 : ℝ) * y ≤ kM i := by
    unfold kM y
    linarith only [Nat.le_ceil ((lateLength i : ℝ) / 65536), pr.lo, length_pos i]
  have hK : K j / b ≤ 5033164800 * y := by
    rw [div_le_iff₀ hb', K, scale_eq pr.top, root]
    linarith only [hs, mul_le_mul_of_nonneg_left hb (show 0 ≤ y by linarith only [hy])]
  have ht : Columns j (kM i) b (0.000002 / y) (0.000131 / y) :=
    columns_scaled hb' (by linarith only [hy]) (by norm_num)
      (by norm_num) (by norm_num) hK
      (show log (lateLength j) ≤ 46 * y by linarith only [hlog,hy]) hc
      (by norm_num) (by norm_num)
  exact ht.unscale hy (by norm_num) (by norm_num)

end CollatzLocal.Gate.Fine
end
