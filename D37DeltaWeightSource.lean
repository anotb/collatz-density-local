module
public import D37DeltaBloomReturn

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.WeightSource
open Finset _root_.CollatzLocal.Five CollatzPosDens.Level.FixedTime
open Source.Contact.River
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option exponentiation.threshold 2000000
open scoped Classical
noncomputable section

variable {B : Finset ℕ}
open RiverCount (reject kept term single)

theorem rejected (low : Small) (hb : Stage.fraction 8972 B ≤ 829/(1000*2^762)) :
    ∑ x ∈ reject B, ticket x ≤ (2057:ℝ)/10^7 := by
  have he : 3 * (B.card:ℝ) / (2 * 3^8972) ≤ 829 / (1000 * 2^762) := by
    unfold Stage.fraction at hb
    have h := (Rat.cast_le (K:=ℝ)).mpr hb
    push_cast at h
    exact h
  have hf : ∀ x ∈ reject B, x%3^8972 ∈ B := fun _ hx => (mem_filter.mp hx).2
  rw [← sum_fiberwise_of_maps_to (g:=fun x => x%3^8972) hf]
  refine (sum_le_sum (fun r _ => single (B:=B) low r)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left he
    (by positivity : (0:ℝ)≤2^753*(126984/10^6))).trans (by norm_num))
  ring

theorem price (low : Small) (hh : 0.0002195 ≤ ∑ y ∈ sources, ticket y)
    (hb : Stage.fraction 8972 B ≤ 829/(1000*2^762)) :
    5 ≤ 6*(2:ℚ)^771*mass (kept B) := by
  have h : (∑ x ∈ reject B, ticket x) + (∑ x ∈ kept B, ticket x) =
      ∑ x ∈ sources, ticket x := sum_filter_add_sum_filter_not sources
        (fun x => x%3^8972 ∈ B) ticket
  have hu : ∑ x ∈ kept B, ticket x ≤ (2:ℝ)^755*1.04*mass (kept B) := by
    rw [mass,Rat.cast_sum,mul_sum]
    apply sum_le_sum
    intro x hx
    rw [Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
    exact ticket_cap (term x hx)
  have hr : 5 ≤ 6*(2:ℝ)^771*mass (kept B) := by linarith only [h,hu,hh,rejected low hb]
  exact_mod_cast hr

#print axioms rejected
#print axioms price
end
end CollatzLocal.Narrow.DensityRoute.Port.WeightSource
end
