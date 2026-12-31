module
public import D37DeltaQuadTable
public import D37DeltaNovAngleDefs
public import D37DeltaNovCore

/-! The length in front of each moving block and the number of
rank-thirteen blocks charged to it. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.BloomMasks

def rank (v : Nat) : Nat :=
  if v=7 ∨ v=8 ∨ v=9 ∨ v=10 then 1 else
  if v=13 ∨ v=14 ∨ v=15 then 2 else
  if v=20 ∨ v=21 then 3 else
  if v=26 ∨ v=27 then 4 else 0

def clearance (v : Nat) : Nat :=
  if v=7 then 64 else if v=8 then 93 else if v=9 then 192 else
  if v=10 then 612 else if v=13 then 275 else if v=14 then 322 else
  if v=15 then 390 else if v=20 then 776 else if v=21 then 855 else
  if v=26 then 1596 else if v=27 then 1668 else 0

def supported (v : Nat) : Prop :=
  v=7 ∨ v=8 ∨ v=9 ∨ v=10 ∨ v=13 ∨ v=14 ∨ v=15 ∨ v=20 ∨ v=21 ∨ v=26 ∨ v=27
instance (v : Nat) : Decidable (supported v) := by unfold supported; infer_instance

theorem reserve {v : Nat} (hv : supported v) :
    21 ≤ clearance v ∧ 3^(13*rank v)*2 ≤ 2^(clearance v) ∧
    v ≤ 13*rank v ∧ 0 < rank v := by
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def Angle (m v c : Nat) : Prop := Clip.Quad.Wave.cert m v c ∨ NovAngle.Angle m v c
instance (m v c : Nat) : Decidable (Angle m v c) := by unfold Angle;infer_instance

#print axioms reserve
end CollatzLocal.Narrow.DensityRoute.Port.BloomMasks
end
