module
public import D37AnchorRaw

/-! Combine consecutive conductor checks without unfolding any of their prices. -/
@[expose] public section
namespace CollatzLocal.AnchorRaw
theorem merge {r i m n : Nat} (h : block r i m) (g : block r (i+m) n) :
    block r i (m+n) := by
  intro j hj
  by_cases he : j < m
  · exact h j he
  have hh := g (j-m) (by omega)
  rw [show i+m+(j-m)=i+j by omega] at hh
  exact hh

#print axioms merge
end CollatzLocal.AnchorRaw
end
