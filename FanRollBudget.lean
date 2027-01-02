module
public import FanCode
import all FanBudget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Independent choices of priors for the rank and the number of turns

At a given rank, sum the decoder costs paid by each turn using the
second prior. Its finite sums are bounded independently of the rank.
-/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Roll
open Finset
open scoped Classical
set_option maxHeartbeats 1600000

def refMass (l t m : ℕ) (G H : ℕ → ℝ) (F : Item → ℝ) (a : Item) : ℝ :=
  3 / 2 * G (rank a.2) * H (turns l t a) *
    (3^(rank a.2) / (3^l * 3^(rank a.2+m-l))) * F a

private theorem collect {G H : ℕ → ℝ} (hG : Prior G) (hH : Prior H) {l t m : ℕ} {A : Finset ℕ}
    {F : Item → ℝ} (hf : Decoder l t A F) {S : Finset Item}
    (hs : ∀ a ∈ S, a.1 ∈ A ∧ sound t a) {D : ℝ} (hd : 0 ≤ D)
    (hc : ∀ T : Finset Item, T ⊆ S → ∀ k : ℕ, (∀ a ∈ T, rank a.2 = k) →
       ((T.image (spot l t)).card : ℝ) * 3^k / (3^l * 3^(k+m-l)) ≤ D) :
    (∑ a ∈ S, refMass l t m G H F a) ≤ 3/2 * D := by
  refine Fan.group (fun a => rank a.2) hG.bound (by positivity) ?_
  intro k T ht hkt
  have hg := hG.pos k
  refine Fan.group (turns l t) hH.bound (by positivity) ?_
  intro j U hu hju
  have hsub : U ⊆ S := fun _ h => ht (hu h)
  have hku : ∀ a ∈ U, rank a.2 = k := fun a h => hkt a (hu h)
  have rows := Fan.address hf (fun a h => hs a (hsub h)) hku hju
  have hh := hH.pos j
  let c := (3:ℝ)/2 * G k * H j
  have hp : 0 ≤ c := by unfold c; positivity
  calc
    _ = c * (3^k / (3^l * 3^(k+m-l))) * (∑ a ∈ U, F a) := by
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro a ha
      rw [refMass,hku a ha,hju a ha]
    _ ≤ c * (3^k / (3^l * 3^(k+m-l))) * ((U.image (spot l t)).card : ℝ) :=
      mul_le_mul_of_nonneg_left rows (by positivity)
    _ = c * (((U.image (spot l t)).card : ℝ) * 3^k / (3^l * 3^(k+m-l))) := by ring
    _ ≤ c * D := mul_le_mul_of_nonneg_left (hc U hsub k hku) hp
    _ = _ := by unfold c; ring

theorem ref_total {G H : ℕ → ℝ} (hG : Prior G) (hH : Prior H) {l t m : ℕ} {A : Finset ℕ} {F : Item → ℝ}
    (hf : Decoder l t A F) {S : Finset Item} (hs : ∀ a ∈ S, a.1 ∈ A ∧ sound t a) :
    (∑ a ∈ S, refMass l t m G H F a) ≤ 3/2 := by
  refine le_trans (collect (m:=m) hG hH hf hs (D:=1) zero_le_one ?_) (le_of_eq (mul_one _))
  intro T hT k hk
  have hu := (count (l:=l) (t:=t) (m:=m) (k:=k) ∅ T
    (fun a h => ⟨(hs a (hT h)).2, hk a h⟩)).1
  apply (div_le_iff₀ (by positivity)).mpr
  rw [one_mul]
  exact_mod_cast hu

theorem ref_hit {G H : ℕ → ℝ} (hG : Prior G) (hH : Prior H) {l t m : ℕ} {A : Finset ℕ} {F : Item → ℝ}
    (hf : Decoder l t A F) (B : Finset ℕ) {S : Finset Item}
    (hs : ∀ a ∈ S, a.1 ∈ A ∧ sound t a) :
    (∑ a ∈ S.filter (fit m B), refMass l t m G H F a) ≤ 3/2 * B.card / 3^m := by
  rw [mul_div_assoc]
  refine collect hG hH hf (fun a h => hs a (mem_filter.mp h).1) (by positivity) ?_
  intro T hT k hk
  have hu := (count (l:=l) (t:=t) (m:=m) (k:=k) B T
    (fun a h => ⟨(hs a (mem_filter.mp (hT h)).1).2, hk a h⟩)).2
  have he : (T.filter fun a => walk a.1 a.2 % 3^m ∈ B) = T :=
    filter_true_of_mem (fun _ h => (mem_filter.mp (hT h)).2)
  rw [he] at hu
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [← mul_assoc (B.card : ℝ)]
  exact_mod_cast hu

#print axioms ref_total
#print axioms ref_hit
end CollatzLocal.TritCube.Path.Fan.Roll
end
end
