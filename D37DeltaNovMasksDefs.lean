module
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.NovMasks

/-- Number of rank-thirteen blocks. Unsupported weights return zero. -/
def rank (v : Nat) : Nat :=
  if v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 then 1 else
  if v = 15 then 2 else if v = 21 then 3 else if v = 27 then 4 else 0

/-- Number of available positions above the moving word. -/
def clearance (v : Nat) : Nat :=
  if v = 7 then 64 else if v = 8 then 93 else if v = 9 then 192 else
  if v = 10 then 612 else if v = 15 then 466 else if v = 21 then 931 else
  if v = 27 then 1668 else 0

def supported (v : Nat) : Prop :=
  v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 15 ∨ v = 21 ∨ v = 27

instance (v : Nat) : Decidable (supported v) := by unfold supported; infer_instance

theorem reserve {v : Nat} (hv : supported v) :
    21 ≤ clearance v ∧ 3^(13*rank v)*2 ≤ 2^(clearance v) ∧
    v ≤ 13*rank v ∧ 0 < rank v := by
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

#print axioms reserve
end CollatzLocal.Narrow.DensityRoute.Port.NovMasks
end
