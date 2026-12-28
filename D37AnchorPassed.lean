module
public import D37AnchorRows
public import D37AnchorDebit

/-! The seven high bands and the middle bands cost a fixed joint payment.
The two open estimates concern only the first forty-six bands. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Allowance
open _root_.CollatzLocal Hulls Tail NoiseRaw
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option exponentiation.threshold 6000

theorem verified : ∀ r < 7, Anchor.Verifies r := by
  intro r hr
  have ht : ∀ r < 7, 1461 ≤ AnchorRaw.heads r ∧ AnchorRaw.heads r ≤ 2853 := by decide +kernel
  have rows : AnchorRaw.block r (AnchorRaw.heads r-1461) (2853-AnchorRaw.heads r) := by
    interval_cases r
    · exact AnchorRaw.row0
    · exact AnchorRaw.row1
    · exact AnchorRaw.row2
    · exact AnchorRaw.row3
    · exact AnchorRaw.row4
    · exact AnchorRaw.row5
    · exact AnchorRaw.row6
  intro i hi hh
  have := ht r hr
  have hu := rows (i-(AnchorRaw.heads r-1461)) (by omega)
  rwa [Nat.add_sub_of_le (by omega : AnchorRaw.heads r-1461 ≤ i)] at hu

theorem both_high : Later set20 ∧ Later set21 :=
  ⟨spend _root_.CollatzLocal.Narrow.Trace.arc_cover verified AnchorRaw.prices20,
    spend _root_.CollatzLocal.Narrow.Trace.arc_cover verified AnchorRaw.prices21⟩

def Remaining : Prop := Lower 20 ∧ Lower 21

theorem reduce (h : Remaining) : ∀ j : ℕ, j=20 ∨ j=21 → Noise (datum j) := by
  intro j hj
  refine noise_of_bands (rows_checked j (by omega)) (budget_bands hj ?_)
  rcases hj with rfl|rfl
  · exact lift_budget (covers (Or.inl rfl)) paid20 AnchorRaw.limited20
      both_high.1 both_middle.1 h.1
  exact lift_budget (covers (Or.inr rfl)) paid21 AnchorRaw.limited21
    both_high.2 both_middle.2 h.2

#print axioms verified
#print axioms both_high
#print axioms reduce
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Allowance
end
