module
public import D37DeltaWinterStop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A stopping date may be shorter than the stated test. Its price
is its exact share of the terminal binary period. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Source.Contact.Pulse
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime LowProof
open Frost (c β)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

theorem stopping_sum {h s H : ℕ} {S : Finset ℕ}
    (hs : ∀ x ∈ S, x < 2^H ∧ Funded h s x) :
    (∑ x ∈ S, (x:ℝ)^(c-1)) ≤ ((rich h s).card:ℝ) * (((2:ℝ)^H)^c/c/2^s) := by
  have hv (x : ℕ) (hx : x ∈ S) : date h x ∈ range (s+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (assigned (hs x hx).2).1)
  have he : ((rich h s).card:ℝ) =
      ∑ u ∈ range (s+1), ((first h u).card:ℝ) * 2^(s-u) :=
    by exact_mod_cast (partition h s).symm
  rw [← sum_fiberwise_of_maps_to (g:=date h) hv,he,sum_mul]
  apply sum_le_sum
  intro u hu
  let V := S.filter fun x => date h x = u
  have hr (x : ℕ) (hx : x ∈ V) : 2^u≤x ∧ x%2^u ∈ first h u := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    have hb := (assigned (hs x h₁).2).2
    rwa [h₂] at hb
  have ha : (∑ x ∈ V, (x:ℝ)^(c-1)) ≤
      ((first h u).card:ℝ)*(((2:ℝ)^H)^c/c/(↑(2^u:ℕ):ℝ)) := by
    rw [← sum_fiberwise_of_maps_to (t:=first h u) (g:=fun x => x%2^u) (fun x hx => (hr _ hx).2),
      ← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro r _
    refine Frost.progression (r:=r) (by positivity) (by positivity) ?_
    intro x hx
    obtain ⟨hy,eq⟩ := mem_filter.mp hx
    exact ⟨(hr x hy).1,by exact_mod_cast (hs x (mem_filter.mp hy).1).1.le,eq⟩
  refine ha.trans_eq ?_
  have hu' : u ≤ s := Nat.le_of_lt_succ (mem_range.mp hu)
  have hq : (2:ℝ)^(s-u)*2^u=2^s := by rw [← pow_add,Nat.sub_add_cancel hu']
  rw [Nat.cast_pow,Nat.cast_ofNat,← hq]
  have hc : 0<c := by norm_num [c]
  field_simp

theorem stopping_fee {h s H m k : ℕ} {S : Finset ℕ}
    (hA : (rich h s).card*2^k ≤ 2^s) (hm : c*H+24 ≤ β m+k)
    (hs : ∀ x ∈ S, x < 2^H ∧ Funded h s x) :
    (∑ x ∈ S, e (-β m)*(x:ℝ)^(c-1)) ≤ 20/2^24 := by
  have hc : 0<c := by norm_num [c]
  have hv : ((rich h s).card:ℝ)*(2:ℝ)^k ≤ 2^s := by exact_mod_cast hA
  have hq' : ((rich h s).card:ℝ)/2^s ≤ ((2:ℝ)^k)⁻¹ := by
    rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact hv
  have he : e (-β m)*((2:ℝ)^H)^c*((2:ℝ)^k)⁻¹ ≤ ((2:ℝ)^24)⁻¹ := by
    have hw : ((2:ℝ)^H)^c = e ((H:ℝ)*c) := by
      rw [← e_nat,e,← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
      rfl
    rw [hw,← e_nat k,← e_neg,← e_add,← e_add]
    apply e_down 24
    push_cast
    linarith only [hm]
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (stopping_sum hs) (e_pos _).le).trans ?_
  calc
    _ = e (-β m)*((2:ℝ)^H)^c*(((rich h s).card:ℝ)/2^s)/c := by ring
    _ ≤ ((2:ℝ)^24)⁻¹/c := div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hq' (mul_nonneg (e_pos _).le (by positivity))).trans he) hc.le
    _ ≤ _ := by norm_num [c]

#print axioms stopping_sum
#print axioms stopping_fee
end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact.Pulse
end
