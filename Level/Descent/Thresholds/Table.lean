module

public import Level.Descent.Thresholds.Numbers
public import Level.Descent.Thresholds.Fraction

/-! Seven lower bounds for the proportion of starts that reach fixed ceilings. -/

@[expose] public section
namespace CollatzLocal.Descent.Record
open Finset CollatzPosDens.Level.FixedTime

open CollatzLocal.Rival CollatzLocal.Slide

theorem numeric {n v c : ℕ} (hn : 9 ≤ n) (hu : n + 4 ≤ 640) (hv : v ≤ 1000000)
    (hp : price 27 43 n ≤ (c : ℝ) / 10 ^ 16)
    (hc : 2.793 + (↑(177301 - 54 * (n + 4)) : ℝ) * 1156800 * (0.494 * (c / 10 ^ 16)) <
        4315.2 * (1 - (v : ℝ) / 1000000)) :
    Fraction (n + 4) ((v : ℝ) / 1000000) := by
  apply fraction hn hu
  · rw [div_le_one (by norm_num)]
    exact_mod_cast hv
  · exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hp (by norm_num)) (fee_nonneg _)) _) hc

theorem below_416 : Fraction 416 (88625 / 1000000) := by
  have h := numeric (n := 412) (v := 88625) (c := 444149696) (by decide) (by decide)
    (by decide) (by simpa only [Nat.cast_ofNat] using stock_416) (by norm_num)
  simpa only [Nat.cast_ofNat] using h

theorem below_433 : Fraction 433 (508730 / 1000000) := by
  have h := numeric (n := 429) (v := 508730) (c := 240696982) (by decide) (by decide)
    (by decide) (by simpa only [Nat.cast_ofNat] using stock_433) (by norm_num)
  simpa only [Nat.cast_ofNat] using h

theorem below_448 : Fraction 448 (716323 / 1000000) := by
  have h := numeric (n := 444) (v := 716323) (c := 139587624) (by decide) (by decide)
    (by decide) (by simpa only [Nat.cast_ofNat] using stock_448) (by norm_num)
  simpa only [Nat.cast_ofNat] using h

theorem below_480 : Fraction 480 (910991 / 1000000) := by
  have h := numeric (n := 476) (v := 910991) (c := 44076466) (by decide) (by decide)
    (by decide) (by simpa only [Nat.cast_ofNat] using stock_480) (by norm_num)
  simpa only [Nat.cast_ofNat] using h

theorem below_512 : Fraction 512 (971531 / 1000000) := by
  have h := numeric (n := 508) (v := 971531) (c := 14038049) (by decide) (by decide)
    (by decide) (by simpa only [Nat.cast_ofNat] using stock_512) (by norm_num)
  simpa only [Nat.cast_ofNat] using h

theorem below_576 : Fraction 576 (996593 / 1000000) := by
  have h := numeric (n := 572) (v := 996593) (c := 1425349) (by decide) (by decide)
    (by decide) (by simpa only [Nat.cast_ofNat] using stock_576) (by norm_num)
  simpa only [Nat.cast_ofNat] using h

theorem below_640 : Fraction 640 (999071 / 1000000) := by
  have h := numeric (n := 636) (v := 999071) (c := 148675) (by decide) (by decide)
    (by decide) (by simpa only [Nat.cast_ofNat] using stock_640) (by norm_num)
  simpa only [Nat.cast_ofNat] using h

end CollatzLocal.Descent.Record
end
