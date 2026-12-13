module

public import Level.Descent.Density.Prices

/-! A further test on odd counts between the two lowest slopes. -/

@[expose] public section
namespace CollatzLocal.Descent.Record
open Finset CollatzPosDens.Level.FixedTime

open CollatzLocal.Rival CollatzLocal.Slide

theorem intermediate (u : ℕ) :
    ∑ m ∈ Ico 1100 u, (↑(ballot 8 13 m).card : ℝ) / 2 ^ m ≤ 2 / 10 ^ 15 := by
  refine (ballot_sum (by decide) 1100 u).trans ?_
  have cert : 2 * stock 8 13 1100 * 10 ^ 15 ≤ 2 * (2 * 8 - 13) * 2 ^ 1100 := by
    rw [stock_eq (C := 2 ^ 1112 - 1) (by decide) (by decide +kernel)]
    decide +kernel
  unfold price
  rw [div_le_div_iff₀ (by positivity) (by positivity), ← mul_assoc]
  exact_mod_cast cert

end CollatzLocal.Descent.Record
end
