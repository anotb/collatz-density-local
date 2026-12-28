module

public import JointMass
import all Level.Five.GateNarrowActivePair

/-!
# The price of both initial clocks

Combine passing probabilities at the intermediate clock before
charging any loss. A path failing both tests is charged only once.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Joint

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active

set_option exponentiation.threshold 1500
set_option maxRecDepth 8192
attribute [local irreducible] count cumulative block tails

variable {S T j r : ℕ}

noncomputable def cdf (r n : ℕ) : ℝ := count r n / (2 : ℝ)^448

private theorem mono (r : ℕ) : Monotone (count r) :=
  monotone_nat_of_le_succ fun n => by rw [count_step];exact Nat.le_add_right ..

private theorem step (r : ℕ) (hn : 1 ≤ j) (hu : j ≤ 448) :
    cdf r j - cdf r (j-1) = prob r j := by
  rcases j with _|j
  · omega
  have he : (2 : ℝ) ^ (448 - (j+1)) * 2 ^ (j+1) = 2 ^ 448 := by
    rw [← pow_add, Nat.sub_add_cancel hu]
  rw [cdf,cdf,count_step, Nat.succ_sub_one, prob, Nat.succ_sub_one]
  push_cast
  rw [← sub_div,add_sub_cancel_left,← he,show 447-j=448-(j+1) by omega]
  field_simp

private theorem incoming (ht : T ∈ Icc 4295 4469) :
    (∑ S ∈ Icc 4088 4223, prob 111 (T-S)) =
    cdf 111 (T-4088) - cdf 111 (T-4224) := by
  rw [mem_Icc] at ht
  let g (S : ℕ) := -cdf 111 (T-S)
  have he (S : ℕ) (hs : S ∈ Icc 4088 4223) : prob 111 (T-S) = g (S+1) - g S := by
    rw [mem_Icc] at hs
    unfold g
    rw [← step (j := T-S) 111 (by omega) (by omega),show T-(S+1) = T-S-1 by omega]
    ring
  rw [sum_congr rfl he,sum_Icc_sub (by decide : 4088 ≤ 4223) g]
  unfold g
  rw [show 4223+1 = (4224 : ℕ) by rfl]
  ring

private theorem outgoing (ht : T ∈ Icc 4295 4469) :
    (∑ U ∈ Icc 4517 4732, prob 119 (U-T)) =
    cdf 119 (4732-T) - cdf 119 (4516-T) := by
  rw [mem_Icc] at ht
  let g (U : ℕ) := cdf 119 (U-T-1)
  have he (U : ℕ) (hs : U ∈ Icc 4517 4732) : prob 119 (U-T) = g (U+1) - g U := by
    rw [mem_Icc] at hs
    unfold g
    rw [← step (j := U-T) 119 (by omega) (by omega),show U+1-T-1 = U-T by omega]
  rw [sum_congr rfl he,sum_Icc_sub (by decide : 4517 ≤ 4732) g]
  unfold g
  rw [show 4732+1-T-1 = 4732-T by omega,show 4517-T-1 = 4516-T by omega]

theorem pass_total :
    (∑ S ∈ window 0, bmass (tails 0 2 S)) = cumulative 175 / (2 : ℝ)^896 := by
  rw [sum_congr rfl (fun S hs => pair hs),sum_comm,
    dates.1,dates.2.1,dates.2.2.1,cumulative_eq,Nat.cast_sum,sum_div]
  refine sum_congr rfl fun T ht => ?_
  rw [← sum_mul,incoming ht,outgoing ht,via,Nat.cast_mul,
    Nat.cast_sub (mono 111 (by omega)),Nat.cast_sub (mono 119 (by omega))]
  unfold cdf
  rw [← sub_div,← sub_div,div_mul_div_comm,← pow_add]

theorem debit :
    0.376 * (∑ S ∈ window 0, (1 - bmass (tails 0 2 S))) ≤ 0.638575 := by
  have h : 376000 * ((136 : ℝ) * 2 ^ 896) ≤
      638575 * (2 : ℝ)^896 + 376000 * cumulative 175 := by exact_mod_cast checked
  rw [sum_sub_distrib,sum_const,first_size,pass_total,nsmul_eq_mul,mul_one]
  push_cast
  linarith only [h]

#print axioms pass_total
#print axioms debit

end CollatzLocal.Narrow.Fourth.Joint
end
