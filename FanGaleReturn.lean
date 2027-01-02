module
public import FanGaleStake
import FanExpectation

/-! The signed stake splits into the return of the cumulative bet and the
binary entropy deficit. The finite identity also covers an empty set. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Gale
open Finset Forecast
set_option maxHeartbeats 1000000

theorem wager_sum {A : Finset ℕ} (r : ℕ → ℕ) (lo hi J R : ℕ) (L : ℝ)
    (M : ℕ → View → ℝ) :
    (∑ i ∈ Ico lo hi, joint maskLaw A J (fun a => stake A r i L (M i (view R a)) a.1)) =
      joint maskLaw A J (fun a => earned A r lo hi L M a.1 (view R a)) +
        ∑ i ∈ Ico lo hi, bits A r i := by
  have hbits (i : ℕ) :
      joint maskLaw A J (fun a => Real.log (1 + Read.signedBias A r a.1 i)) = bits A r i := by
    simp only [joint,expected_const maskFair,wager_avg]
  have hsum (f : ℕ → Item → ℝ) :
      joint maskLaw A J (fun a => ∑ i ∈ Ico lo hi, f i a) =
        ∑ i ∈ Ico lo hi, joint maskLaw A J (f i) := by
    simp only [joint_live maskFair 0,mul_sum]
    rw [sum_comm]
  rw [← sub_eq_iff_eq_add,← sum_sub_distrib]
  unfold earned
  rw [hsum (fun i a => wager A r i L (M i (view R a)) a.1)]
  refine sum_congr rfl fun i _ => ?_
  rw [← hbits i]
  simp only [joint_live maskFair 0,wager,mul_sub,sum_sub_distrib]

#print axioms wager_sum
end CollatzLocal.TritCube.Path.Fan.Tide.Gale
end
end
