module

public import Level.Five.GateDownWindow
public import Level.Five.GateDownSum
public import Level.Five.GateDownRemainder

/-! A bound at the starting scale for every label with the given interval budget. -/

@[expose] public section
namespace CollatzLocal.Descent
open Finset

theorem starting_net {F : ℕ → Prop} {A : ℝ} (hf : Stable F) (budget : BandCost F A) :
    ∑ k ∈ Ico 87000 117000, net F firstScale k ≤ A + 0.064 := by
  have hs := pay_sources hf budget ((range (span 2340000)).filter Odd) (by
    intro x hx
    exact ⟨(mem_filter.mp hx).2, (mem_range.mp (mem_filter.mp hx).1).trans_le span_max⟩)
  rw [← received, initial] at hs
  linarith only [hs, residue_cost F]

#print axioms starting_net

end CollatzLocal.Descent
end
