module
public import D37RelayVisit
public import D37RelayOpen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! With the stronger opening no preliminary rotations are needed.
Apply the aperture directly to the five-stage exception set. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.RelayCount
open Finset _root_.CollatzLocal.Five CollatzPosDens.Level.FixedTime
open Source.Contact.Secondary
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option exponentiation.threshold 2000000
open scoped Classical
noncomputable section

def reject (B : Finset ℕ) := sources.filter fun x => x%3^8972 ∈ B
def kept (B : Finset ℕ) := sources.filter fun x => x%3^8972 ∉ B

variable {B E : Finset ℕ}

theorem term (x : ℕ) (h : x∈kept B) : Terminal x :=
  source_iff.mp (mem_filter.mp h).1

theorem single (low : Small) (r : ℕ) :
    ∑ x ∈ reject B with x%3^8972 = r, ticket x ≤
      2^753*((190476:ℝ)/10^6/(3:ℝ)^8972) := by
  have ht (x : ℕ) (hx : x ∈ reject B) : Terminal x := source_iff.mp (mem_filter.mp hx).1
  have hu := Aperture.bound (reject B) r (fun x hx => (ht x hx).odd)
    (fun x hx => ⟨(ht x hx).high,(ht x hx).roof_lt⟩)
    (fun x hx => ((ht x hx).clocks low).2)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ)≤2^753))
  rw [mul_sum]
  exact sum_congr rfl fun x hx => ticket_eq (ht x (mem_filter.mp hx).1).odd.pos

theorem rejected (low : Small) (hb : Stage.fraction 8972 B ≤ endCap) :
    ∑ x ∈ reject B, ticket x ≤ (325:ℝ)/10^6 := by
  have he : 3 * (B.card:ℝ) / (2 * 3^8972) ≤ 131 / (100 * 2^762) := by
    unfold Stage.fraction endCap at hb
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

theorem price (low : Small) (hh : 0.000342 ≤ ∑ y ∈ sources, ticket y)
    (hb : Stage.fraction 8972 B ≤ endCap) :
    1 ≤ (2:ℚ)^771*mass (kept B) := by
  have h : (∑ x ∈ reject B, ticket x) + (∑ x ∈ kept B, ticket x) =
      ∑ x ∈ sources, ticket x := sum_filter_add_sum_filter_not sources
        (fun x => x%3^8972 ∈ B) ticket
  have hu : ∑ x ∈ kept B, ticket x ≤ (2:ℝ)^755*1.04*mass (kept B) := by
    rw [mass,Rat.cast_sum,mul_sum]
    apply sum_le_sum
    intro x hx
    rw [Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
    exact ticket_cap (term x hx)
  have hr : 1 ≤ (2:ℝ)^771*mass (kept B) := by linarith only [h,hu,hh,rejected low hb]
  exact_mod_cast hr

theorem success (low : Small) (hh : 0.000342 ≤ ∑ y ∈ sources, ticket y)
    (hi : Stage.fraction 2091 E ≤ beginCap) (hs : Stage.Comparisons (Stage.Target E)) :
    ∃ S : Finset ℕ, (1 ≤ (2:ℚ)^771*mass S) ∧ (∀ x ∈ S, InBand x) ∧
      ∀ x ∈ S, Stage.Reach (Stage.Target E) x 19797 6881 20410 292 55 := by
  obtain ⟨B,hb,h⟩ := five hi hs
  refine ⟨kept B,price low hh hb,?_,?_⟩
  · intro x hx
    have ht := term x hx
    refine ⟨ht.high,?_,ht.odd,(ht.clocks low).1⟩
    rw [← pow_add]
    exact ht.roof_lt
  · intro x hx
    have ht := term x hx
    obtain ⟨W,hw,hg⟩ := h x (mem_filter.mp hx).2
      (fun h => ht.unit (Nat.mod_eq_zero_of_dvd h)) ht.odd.pos
    refine ⟨W,hw,?_⟩
    intro w hi
    obtain ⟨ha,hm,hk,hl,hu⟩ := hg _ hi
    refine ⟨ha,hm,hk,hl.trans ?_,hu⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (by decide : 287≤292)) (by positivity))
      (bwt_pos _).le

#print axioms rejected
#print axioms success
end
end CollatzLocal.Narrow.DensityRoute.Port.RelayCount
end
