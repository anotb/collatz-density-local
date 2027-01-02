module
public import FanTwinQuadDef
public import FanTwinQuadRaw

/-! Match each packed seed to the two-step rational observable and bound
each intermediate lane before applying the arithmetic identities. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad
open Jet.High
open Tide.Pack (share share_le lifts)

set_option maxHeartbeats 290000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1500000

def Correct (sg flip : Bool) : Prop :=
  ∀ i : Fin 2187, Raw.seed sg flip i = seed sg flip i ∧ Raw.seed sg flip i ≤ 1073741824

instance (sg flip : Bool) : Decidable (Correct sg flip) := by unfold Correct; infer_instance

private def Slice (sg flip : Bool) (k : ℕ) : Prop :=
  ∀ j : Fin 243, let i := 243*k+j.val
    Raw.seed sg flip i = seed sg flip i ∧ Raw.seed sg flip i ≤ 1073741824

private instance (sg flip : Bool) (k : ℕ) : Decidable (Slice sg flip k) := by
  unfold Slice
  infer_instance

set_option Elab.async false
private theorem slice00_0 : Slice false false 0 := by decide +kernel
private theorem slice00_1 : Slice false false 1 := by decide +kernel
private theorem slice00_2 : Slice false false 2 := by decide +kernel
private theorem slice00_3 : Slice false false 3 := by decide +kernel
private theorem slice00_4 : Slice false false 4 := by decide +kernel
private theorem slice00_5 : Slice false false 5 := by decide +kernel
private theorem slice00_6 : Slice false false 6 := by decide +kernel
private theorem slice00_7 : Slice false false 7 := by decide +kernel
private theorem slice00_8 : Slice false false 8 := by decide +kernel
private theorem slice01_0 : Slice false true 0 := by decide +kernel
private theorem slice01_1 : Slice false true 1 := by decide +kernel
private theorem slice01_2 : Slice false true 2 := by decide +kernel
private theorem slice01_3 : Slice false true 3 := by decide +kernel
private theorem slice01_4 : Slice false true 4 := by decide +kernel
private theorem slice01_5 : Slice false true 5 := by decide +kernel
private theorem slice01_6 : Slice false true 6 := by decide +kernel
private theorem slice01_7 : Slice false true 7 := by decide +kernel
private theorem slice01_8 : Slice false true 8 := by decide +kernel
private theorem slice10_0 : Slice true false 0 := by decide +kernel
private theorem slice10_1 : Slice true false 1 := by decide +kernel
private theorem slice10_2 : Slice true false 2 := by decide +kernel
private theorem slice10_3 : Slice true false 3 := by decide +kernel
private theorem slice10_4 : Slice true false 4 := by decide +kernel
private theorem slice10_5 : Slice true false 5 := by decide +kernel
private theorem slice10_6 : Slice true false 6 := by decide +kernel
private theorem slice10_7 : Slice true false 7 := by decide +kernel
private theorem slice10_8 : Slice true false 8 := by decide +kernel
private theorem slice11_0 : Slice true true 0 := by decide +kernel
private theorem slice11_1 : Slice true true 1 := by decide +kernel
private theorem slice11_2 : Slice true true 2 := by decide +kernel
private theorem slice11_3 : Slice true true 3 := by decide +kernel
private theorem slice11_4 : Slice true true 4 := by decide +kernel
private theorem slice11_5 : Slice true true 5 := by decide +kernel
private theorem slice11_6 : Slice true true 6 := by decide +kernel
private theorem slice11_7 : Slice true true 7 := by decide +kernel
private theorem slice11_8 : Slice true true 8 := by decide +kernel

private theorem checked (sg flip : Bool) (k : ℕ) (hk : k<9) : Slice sg flip k := by
  cases sg <;> cases flip <;>
    rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact slice00_0
  · exact slice00_1
  · exact slice00_2
  · exact slice00_3
  · exact slice00_4
  · exact slice00_5
  · exact slice00_6
  · exact slice00_7
  · exact slice00_8
  · exact slice01_0
  · exact slice01_1
  · exact slice01_2
  · exact slice01_3
  · exact slice01_4
  · exact slice01_5
  · exact slice01_6
  · exact slice01_7
  · exact slice01_8
  · exact slice10_0
  · exact slice10_1
  · exact slice10_2
  · exact slice10_3
  · exact slice10_4
  · exact slice10_5
  · exact slice10_6
  · exact slice10_7
  · exact slice10_8
  · exact slice11_0
  · exact slice11_1
  · exact slice11_2
  · exact slice11_3
  · exact slice11_4
  · exact slice11_5
  · exact slice11_6
  · exact slice11_7
  · exact slice11_8

theorem correct (sg flip : Bool) : Correct sg flip := by
  intro i
  have hi := i.isLt
  have h := checked sg flip (i.val/243) (by omega) ⟨i.val%243,Nat.mod_lt _ (by decide)⟩
  change Raw.seed sg flip (243*(i.val/243)+i.val%243) = seed sg flip (243*(i.val/243)+i.val%243)
    ∧ Raw.seed sg flip (243*(i.val/243)+i.val%243) ≤ 1073741824 at h
  rwa [show 243*(i.val/243)+i.val%243=i.val by omega] at h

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
      have hu := ih flip (2*x%3^13)
      have hv (i : ℕ) : lifts 13 (logical sg t (!flip)) i ≤ 1073741824 + 3*t :=
        max_le (ih _ _) (max_le (ih _ _) (ih _ _))
      have hw := Nat.add_le_add (Nat.mul_le_mul_left (1073741824-p) hu)
        (Nat.mul_le_mul_left p (hv ((2*x-1)/3%3^12)))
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
end CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad
end
