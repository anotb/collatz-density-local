module
public import D37FoldTurns
public import D37DeltaBloomTags

/-! Split the two 80-bit fields before averaging the three-trit tags. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Decode
open Finset
open _root_.CollatzLocal.Dyad (unitAt prices prices_front)
open _root_.CollatzLocal.Dyad.Turn
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def Prices.pairs (P : Prices) (u : List ℕ) (x y : ℕ) :=
  ∑ r ∈ lagSet, ∑ e ∈ range 1024, P.foldCell u ⟨r,e,x,y⟩

theorem Prices.fold_at (P : Prices) (u : List ℕ) (x y : ℕ) :
    (∑ r ∈ lagSet, ∑ e ∈ range (period u).toNat, P.turn u ⟨r,e,x,y⟩) ≤
      (2:ℚ)^u.length * 8 / meanPi * P.pairs u x y := by
  simp only [Prices.pairs,period_blocks,Nat.cast_sum,Finset.mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [range_blocks,Finset.sum_comm]
  refine sum_le_sum fun e _ => ?_
  let s := Record.mk r e x y
  have he (j : ℕ) : Record.mk r ((j*1024+e:ℕ):ℤ) x y =
      s.bump (1024*(j:ℤ)) := by
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,mul_comm,add_comm]
    rfl
  simp only [he]
  exact P.fold_cell u s

namespace Packed
variable {x y : ℕ}

theorem grid_exact (hx : x ∈ tritSet) (hy : y ∈ tritSet) :
    (∑ z ∈ lagSet, payment prices witness z x y) = joint x y := by
  rw [unit_image] at hx hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  rw [← index_lag]
  exact (sum11_eq (fun z => bill prices witness z i j)).symm.trans (entries i j (mem_range.mp hi) (mem_range.mp hj))

theorem first_coord (x y : ℕ) : paired.pairs [0,0] x y < T := by
  refine lt_of_le_of_lt (b:=lagSet.card*((range 1024).card*(30000000*R))) ?_ ?_
  · exact sum_cap fun _ hz => sum_cap fun _ hi => foldcell_small prices_front hz x y (mem_range.mp hi)
  rw [show lagSet.card=11 by decide +kernel,card_range]
  decide +kernel

theorem grid_caps :
    ∀ x ∈ tritSet, ∀ y ∈ tritSet, twoCell x y < T := by decide +kernel

theorem matrix_pair (hx : x ∈ tritSet) (hy : y ∈ tritSet) :
    paired.pairs [0,0] x y = twoCell x y ∧ paired.pairs [0,1,0] x y = threeCell x y := by
  have hl : Light prices witness := lt_of_eq_of_lt total (by decide +kernel : target < bad)
  have hs : (∑ z ∈ lagSet, payment prices witness z x y) =
      ∑ z ∈ lagSet, ∑ e ∈ range 1024, encoded (read prices) ⟨z,e,x,y⟩ :=
    sum_congr rfl (fun _ hz => decoded_sum prices_front hl hz hx hy)
  apply separate (first_coord x y) (grid_caps x hx y hy)
  rw [← show joint x y = twoCell x y + T * threeCell x y from rfl, ← grid_exact hx hy,hs]
  simp only [paired,Prices.pairs,encoded,sum_add_distrib,Finset.mul_sum]

#print axioms matrix_pair
#print axioms Prices.fold_at
end Packed
end CollatzLocal.Narrow.DensityRoute.Port.Decode
end
