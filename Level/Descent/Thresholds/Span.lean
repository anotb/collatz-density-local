module

public import Level.Descent.Density.Pin

/-! Keeping the signed excess fixed bounds how many pairs of counts can occur. -/

@[expose] public section
namespace CollatzLocal.Descent.Record
open Finset CollatzPosDens.Level.FixedTime

open CollatzLocal.Rival CollatzLocal.Slide

def dev (x t : ℕ) := 2 * oddCount x t + 53300 - t

variable {x y t u z : ℕ}

theorem factor (ht : t ≤ 2 * oddCount x t + 53300) :
    gain x t * 2 ^ 53300 = (3 / 4 : ℝ) ^ oddCount x t * 2 ^ dev x t := by
  unfold gain dev
  rw [div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff
    (by positivity) (by positivity), mul_assoc _ ((2 : ℝ) ^ (_ - _)), ← pow_add,
    Nat.sub_add_cancel ht, pow_add (2 : ℝ) (2 * _), pow_mul]
  rw [show (2 : ℝ)^2 = 4 by norm_num]
  rw [mul_assoc, mul_comm ((2 : ℝ) ^ 53300)]

theorem span (hz : 128 ≤ z) (hx : Pinned z t x) (hy : Pinned z u y)
    (ht : t ≤ 2 * oddCount x t + 53300) (hu : u ≤ 2 * oddCount y u + 53300)
    (hd : dev x t = dev y u) :
    oddCount y u < oddCount x t + 48200 := by
  have hl : gain x t * 2 ^ 218000 ≤ (z : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hx.2.1) (gain_pos x t).le)
      hx.2.2.2.2.1
  have hh : (z : ℝ) ≤ gain y u * 2 ^ 238000 * 2 := by
    have h : (128 : ℝ) ≤ z := by exact_mod_cast hz
    have he : gain y u * y ≤ gain y u * 2 ^ 238000 :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hy.2.2.1.le) (gain_pos y u).le
    apply le_trans _ (mul_le_mul_of_nonneg_right he (by norm_num))
    linarith only [h,hy.2.2.2.2.2]
  have hc : gain x t ≤ gain y u * 2 ^ 20001 := by
    apply le_of_mul_le_mul_right _ (show 0 < (2 : ℝ) ^ 218000 by positivity)
    rw [show (20001 : ℕ) = 20000 + 1 by decide, pow_succ (2 : ℝ) 20000]
    rw [show (238000 : ℕ) = 20000 + 218000 by decide, pow_add (2 : ℝ)] at hh
    convert hl.trans hh using 1
    ac_rfl
  have he := mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤ 2 ^ 53300 by positivity)
  rw [mul_right_comm (gain y u), factor ht, factor hu, hd,
      mul_right_comm _ ((2 : ℝ) ^ dev y u),
      mul_le_mul_iff_left₀ (by positivity)] at he
  by_contra! bad
  have h1 := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 3 / 4 by norm_num) (by norm_num) bad
  rw [pow_add] at h1
  have h2 : (3 / 4 : ℝ) ^ 48200 * 2 ^ 20001 < 1 := by
    rw [div_pow, div_mul_eq_mul_div, div_lt_one (by positivity)]
    exact_mod_cast (show (3 : ℕ) ^ 48200 * 2 ^ 20001 < 4 ^ 48200 by decide +kernel)
  have h3 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 ^ 20001 by positivity)
  rw [mul_assoc] at h3
  exact (he.trans h3).not_gt
    (mul_lt_of_lt_one_right (by positivity) h2)

end CollatzLocal.Descent.Record
end
