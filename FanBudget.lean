module
public import FanCode
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Total decoder prices

At a fixed rank and turn count, group the words by terminal address.
Each address costs at most one. The geometric weights on turns and the
prior on ranks each sum to at most one over any finite set.
-/

@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 900000

private theorem geometric (s : Finset ℕ) : (∑ j ∈ s, (1/2:ℝ)^(j+1)) ≤ 1 := by
  have hr (n : ℕ) : (∑ j ∈ range n, (1/2:ℝ)^(j+1)) = 1 - (1/2:ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring
  let n := (∑ j ∈ s, j) + 1
  have hsub : s ⊆ range n := by
    intro j hj
    have hj' : j ≤ ∑ k ∈ s, k := single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) hj
    exact mem_range.mpr (Nat.lt_succ_of_le hj')
  calc
    _ ≤ ∑ j ∈ range n, (1/2:ℝ)^(j+1) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 1 := by rw [hr]; exact sub_le_self _ (by positivity)

private theorem group {S : Finset Item} {v : Item → ℝ} (index : Item → ℕ) {w : ℕ → ℝ}
    (hw : ∀ s : Finset ℕ, (∑ j ∈ s, w j) ≤ 1) {D : ℝ} (hd : 0 ≤ D)
    (row : ∀ i (T : Finset Item), T ⊆ S → (∀ a ∈ T, index a = i) → (∑ a ∈ T, v a) ≤ D * w i) :
    (∑ a ∈ S, v a) ≤ D := by
  have hm : ∀ a ∈ S, index a ∈ S.image index := fun _ h => mem_image_of_mem _ h
  calc
    _ = ∑ i ∈ S.image index, ∑ a ∈ S with index a = i, v a :=
      (sum_fiberwise_of_maps_to hm v).symm
    _ ≤ ∑ i ∈ S.image index, D * w i := by
      apply sum_le_sum
      intro i _
      exact row i _ (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
    _ ≤ D := by rw [← mul_sum]; exact mul_le_of_le_one_right hd (hw _)

private theorem address {l t : ℕ} {A : Finset ℕ} {F : Item → ℝ} (hf : Decoder l t A F)
    {S : Finset Item} {k j : ℕ} (hs : ∀ a ∈ S, a.1 ∈ A ∧ sound t a)
    (hk : ∀ a ∈ S, rank a.2 = k) (hj : ∀ a ∈ S, turns l t a = j) :
    (∑ a ∈ S, F a) ≤ ((S.image (spot l t)).card : ℝ) := by
  have hm : ∀ a ∈ S, spot l t a ∈ S.image (spot l t) := fun _ h => mem_image_of_mem _ h
  calc
    _ = ∑ Z ∈ S.image (spot l t), ∑ a ∈ S with spot l t a = Z, F a :=
      (sum_fiberwise_of_maps_to hm F).symm
    _ ≤ ∑ _Z ∈ S.image (spot l t), (1:ℝ) := by
      refine sum_le_sum ?_
      intro Z _
      refine hf.row _ k j Z ?_
      intro a ha
      obtain ⟨h,hz⟩ := mem_filter.mp ha
      exact ⟨(hs a h).1, (hs a h).2, hk a h, hj a h, hz⟩
    _ = _ := by simp

private theorem collect {G : ℕ → ℝ} (hG : Prior G) {l t m : ℕ} {A : Finset ℕ}
    {F : Item → ℝ} (hf : Decoder l t A F) {S : Finset Item}
    (hs : ∀ a ∈ S, a.1 ∈ A ∧ sound t a) {D : ℝ} (hd : 0 ≤ D)
    (hc : ∀ T : Finset Item, T ⊆ S → ∀ k : ℕ, (∀ a ∈ T, rank a.2 = k) →
       ((T.image (spot l t)).card : ℝ) * 3^k / (3^l * 3^(k+m-l)) ≤ D) :
    (∑ a ∈ S, refMass l t m G F a) ≤ 3/2 * D := by
  refine group (fun a => rank a.2) hG.bound (by positivity) ?_
  intro k T ht hkt
  have hg := hG.pos k
  refine group (turns l t) geometric (by positivity) ?_
  intro j U hu hju
  have hsub : U ⊆ S := fun _ h => ht (hu h)
  have hku : ∀ a ∈ U, rank a.2 = k := fun a h => hkt a (hu h)
  have rows := address hf (fun a h => hs a (hsub h)) hku hju
  let c := (3:ℝ)/2 * G k * (1/2)^(j+1)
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

theorem ref_total {G : ℕ → ℝ} (hG : Prior G) {l t m : ℕ} {A : Finset ℕ} {F : Item → ℝ}
    (hf : Decoder l t A F) {S : Finset Item} (hs : ∀ a ∈ S, a.1 ∈ A ∧ sound t a) :
    (∑ a ∈ S, refMass l t m G F a) ≤ 3/2 := by
  refine le_trans (collect (m:=m) hG hf hs (D:=1) zero_le_one ?_) (le_of_eq (mul_one _))
  intro T hT k hk
  have hu := (count (l:=l) (t:=t) (m:=m) (k:=k) ∅ T
    (fun a h => ⟨(hs a (hT h)).2, hk a h⟩)).1
  apply (div_le_iff₀ (by positivity)).mpr
  rw [one_mul]
  exact_mod_cast hu

theorem ref_hit {G : ℕ → ℝ} (hG : Prior G) {l t m : ℕ} {A : Finset ℕ} {F : Item → ℝ}
    (hf : Decoder l t A F) (B : Finset ℕ) {S : Finset Item}
    (hs : ∀ a ∈ S, a.1 ∈ A ∧ sound t a) :
    (∑ a ∈ S.filter (fit m B), refMass l t m G F a) ≤ 3/2 * B.card / 3^m := by
  rw [mul_div_assoc]
  refine collect hG hf (fun a h => hs a (mem_filter.mp h).1) (by positivity) ?_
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
end CollatzLocal.TritCube.Path.Fan
end
end
