module
public import D37Statement
public import D37Both

/-! The statement involves one ordinary orbit. The proof may test it using
the ordinary and accelerated maps, since both count up to the first hit. -/
public section
namespace CollatzInterval
open CollatzLocal

theorem agrees (N : ℕ) : D N = (Five.clockBand N).card := by
  rw [D,FirstVisit.band_eq,FirstVisit.band]
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_filter]
  rfl


theorem divide {P N : ℕ}
    (h : ⌊(1 / 2 ^ P : ℚ) * N⌋₊ ≤ (Five.clockBand N).card) :
    N / 2^P ≤ D N := by
  rw [agrees,FirstVisit.band_eq]
  exact FirstVisit.count h

theorem empty_three : D 3 = 0 := by
  rw [agrees]
  apply Finset.card_eq_zero.mpr
  refine Finset.eq_empty_of_forall_notMem fun x h => ?_
  obtain ⟨hr,hl,ho,_⟩ := Finset.mem_filter.mp h
  rw [Finset.mem_range] at hr
  have := Nat.odd_iff.mp ho
  omega

#print axioms agrees
#print axioms divide
#print axioms empty_three
end CollatzInterval
end
