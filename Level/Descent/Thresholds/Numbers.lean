module

public import Level.Descent.Density.Prices

/-! Integer upper bounds on the costs of the surviving parity words. -/

@[expose] public section
namespace CollatzLocal.Descent.Record
open Finset CollatzPosDens.Level.FixedTime

open CollatzLocal.Rival CollatzLocal.Slide

theorem stock_price {n k : ℕ}
    (hc : 2 * stock 27 43 n * 10 ^ 16 ≤ k * (2 * 27 - 43) * 2 ^ n) :
    price 27 43 n ≤ (k : ℝ) / 10 ^ 16 := by
  unfold price
  rw [div_le_div_iff₀ (by positivity) (by positivity), ← mul_assoc]
  exact_mod_cast hc

theorem stock_416 : price 27 43 412 ≤ 444149696 / 10 ^ 16 := by
  have hc : 2 * stock 27 43 412 * 10 ^ 16 ≤ 444149696 * (2 * 27 - 43) * 2 ^ 412 := by
    rw [stock_eq (C := 2 ^ 424 - 1) (by decide) (by decide +kernel)]
    decide +kernel
  simpa only [Nat.cast_ofNat] using stock_price hc

theorem stock_433 : price 27 43 429 ≤ 240696982 / 10 ^ 16 := by
  have hc : 2 * stock 27 43 429 * 10 ^ 16 ≤ 240696982 * (2 * 27 - 43) * 2 ^ 429 := by
    rw [stock_eq (C := 2 ^ 441 - 1) (by decide) (by decide +kernel)]
    decide +kernel
  simpa only [Nat.cast_ofNat] using stock_price hc

theorem stock_448 : price 27 43 444 ≤ 139587624 / 10 ^ 16 := by
  have hc : 2 * stock 27 43 444 * 10 ^ 16 ≤ 139587624 * (2 * 27 - 43) * 2 ^ 444 := by
    rw [stock_eq (C := 2 ^ 456 - 1) (by decide) (by decide +kernel)]
    decide +kernel
  simpa only [Nat.cast_ofNat] using stock_price hc

theorem stock_480 : price 27 43 476 ≤ 44076466 / 10 ^ 16 := by
  have hc : 2 * stock 27 43 476 * 10 ^ 16 ≤ 44076466 * (2 * 27 - 43) * 2 ^ 476 := by
    rw [stock_eq (C := 2 ^ 488 - 1) (by decide) (by decide +kernel)]
    decide +kernel
  simpa only [Nat.cast_ofNat] using stock_price hc

theorem stock_512 : price 27 43 508 ≤ 14038049 / 10 ^ 16 := by
  have hc : 2 * stock 27 43 508 * 10 ^ 16 ≤ 14038049 * (2 * 27 - 43) * 2 ^ 508 := by
    rw [stock_eq (C := 2 ^ 520 - 1) (by decide) (by decide +kernel)]
    decide +kernel
  simpa only [Nat.cast_ofNat] using stock_price hc

theorem stock_576 : price 27 43 572 ≤ 1425349 / 10 ^ 16 := by
  have hc : 2 * stock 27 43 572 * 10 ^ 16 ≤ 1425349 * (2 * 27 - 43) * 2 ^ 572 := by
    rw [stock_eq (C := 2 ^ 584 - 1) (by decide) (by decide +kernel)]
    decide +kernel
  simpa only [Nat.cast_ofNat] using stock_price hc

theorem stock_640 : price 27 43 636 ≤ 148675 / 10 ^ 16 := by
  have hc : 2 * stock 27 43 636 * 10 ^ 16 ≤ 148675 * (2 * 27 - 43) * 2 ^ 636 := by
    rw [stock_eq (C := 2 ^ 648 - 1) (by decide) (by decide +kernel)]
    decide +kernel
  simpa only [Nat.cast_ofNat] using stock_price hc

end CollatzLocal.Descent.Record
end
