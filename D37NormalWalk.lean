module
public import D37NormalData

/-! Endpoints of the supporting-line certificate. The last bound is for
    every nonempty fiber even where the normal cdf lies below the mesh. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Normal

def gain (C i : Nat) : Nat := lower i - upper (i-C)

inductive Walk (C g p : Nat) : Nat → Prop
  | start (i : Nat) (hi : i < 15325)
      (h : 1024 * upper (i-C) ≤ (1024-g) * lower i) : Walk C g p i
  | step {i : Nat} (prior : Walk C g p i)
      (j v : Nat) (hij : i ≤ j) (hj : j < 15325)
      (hv : v^65536 ≤ 2^(gain C i) * (2^80)^65536)
      (h : 1024*upper (j-C) * 2^78 + p*2^80 ≤ (1024-g)*lower j * 2^78 + p*v) :
      Walk C g p j

def Supported (C g p m : Nat) : Prop :=
  ∃ i v : Nat, Walk C g p i ∧ v^65536 ≤ 2^(gain C i) * (2^80)^65536 ∧
    g*m*2^104 + p*2^80*1024 ≤ p*v*1024

theorem Walk.index {C g p i : Nat} (h : Walk C g p i) : i < 15325 := by
  cases h with
  | start _ hi _ => exact hi
  | step _ _ _ _ hj _ _ => exact hj

#print axioms Walk.index
end CollatzLocal.Narrow.DensityRoute.Port.Normal
end
