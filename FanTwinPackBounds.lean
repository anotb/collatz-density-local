module
public import FanTwinPackDef
public import FanTwinPackRaw

/-! Match each packed seed to the two-step rational observable and bound
each intermediate lane before applying the arithmetic identities. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
open Jet.High
open Tide.Pack (share share_le lifts)

set_option maxHeartbeats 290000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1500000

def Correct (sg flip : Bool) : Prop :=
  ∀ i : Fin 2187, Raw.seed sg flip i = seed sg flip i ∧ Raw.seed sg flip i ≤ 1073741824

instance (sg flip : Bool) : Decidable (Correct sg flip) := by unfold Correct; infer_instance

theorem correct00 : Correct false false := by decide +kernel
theorem correct01 : Correct false true := by decide +kernel
theorem correct10 : Correct true false := by decide +kernel
theorem correct11 : Correct true true := by decide +kernel

theorem correct (sg flip : Bool) : Correct sg flip := by
  cases sg <;> cases flip
  · exact correct00
  · exact correct01
  · exact correct10
  · exact correct11

theorem seed_raw (sg flip : Bool) (r : ℕ) :
    Raw.seed sg flip r = seed sg flip (r%2187) := by
  have h : Raw.seed sg flip (r%2187) = seed sg flip (r%2187) :=
    (correct sg flip ⟨_,Nat.mod_lt _ (by decide)⟩).1
  rwa [Raw.seed,Nat.mod_mod] at h

theorem seed_le (sg flip : Bool) (x : ℕ) : seed sg flip (x%2187) ≤ 1073741824 := by
  have h := correct sg flip ⟨x%2187,Nat.mod_lt _ (by decide)⟩
  exact h.1.symm.trans_le h.2

theorem logical_le (sg : Bool) (t : ℕ) (flip : Bool) (x : ℕ) :
    logical sg t flip x ≤ 1073741824 + 3*t := by
  induction t generalizing x flip with
  | zero => exact seed_le sg flip _
  | succ t ih =>
    rw [logical]
    split
    · let p := share (x%243)
      have hp : p ≤ 1073741824 := share_le _
      have hu := ih flip (2*x%3^16)
      have hv (i : ℕ) : lifts 16 (logical sg t (!flip)) i ≤ 1073741824 + 3*t :=
        max_le (ih _ _) (max_le (ih _ _) (ih _ _))
      have hw := Nat.add_le_add (Nat.mul_le_mul_left (1073741824-p) hu)
        (Nat.mul_le_mul_left p (hv ((2*x-1)/3%3^15)))
      rw [←add_mul,Nat.sub_add_cancel hp] at hw
      unfold p at hw
      unfold numerator
      apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      omega
    · exact (ih _ _).trans (by omega)

#print axioms correct
#print axioms seed_raw
#print axioms logical_le
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
end

