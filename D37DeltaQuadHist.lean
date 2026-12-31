module
public import D37DeltaQuadHistBound

/-! Histograms of the four-bit directed Lipschitz functions.

The top and bottom classes at range three must be contained in an
incidence graph with no four-cycle. The two cuts isolating those
classes give the additional bounds on the interior levels. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad
open Finset
set_option maxRecDepth 14000
set_option maxHeartbeats 3800000

namespace Hist
private abbrev opposite (i j : Fin 16) := j = i+11 ∨ j = i+15

private theorem step : ∀ i j : Fin 16, arc i j → c i j ≤ 1 := by decide +kernel

private theorem paths : ∀ i j : Fin 16, c i j ≤ 2 ∨
    (∃ k : Fin 16, c i k ≤ 1 ∧ c k j ≤ 1) ∨
    (c i j = 3 ∧ opposite i j) := by decide +kernel

private theorem reverse_pair : ∀ i j : Fin 16, opposite i j → i = j+5 ∨ i = j+1 :=
  by decide +kernel

private theorem no_square : ∀ i j : Fin 16, i ≠ j →
    opposite j (i+11) → opposite j (i+15) → False := by decide +kernel

private theorem narrow {A B : Finset (Fin 16)} (ha : 0 < A.card) (hb : 0 < B.card)
    (h : ∀ i ∈ B, ∀ j ∈ A, opposite i j) :
    A.card ≤ 2 ∧ B.card ≤ 2 ∧ A.card + B.card ≤ 3 := by
  obtain ⟨i,hi⟩ := card_pos.mp hb
  obtain ⟨j,hj⟩ := card_pos.mp ha
  have ua : A ⊆ {i+11,i+15} := by
    intro x hx
    rw [mem_insert,mem_singleton]
    exact h i hi x hx
  have ub : B ⊆ {j+5,j+1} := by
    intro x hx
    rw [mem_insert,mem_singleton]
    exact reverse_pair x j (h x hx j hj)
  have hv : A.card ≤ 2 := (card_le_card ua).trans card_le_two
  have hw : B.card ≤ 2 := (card_le_card ub).trans card_le_two
  refine ⟨hv,hw,?_⟩
  by_cases ht : B.card ≤ 1
  · omega
  obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp (not_le.mp ht)
  have hc : A.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    have hh (u v : Fin 16) (hu : u ∈ A) (hv : v ∈ A)
        (he : u = p+11) (hf : v = p+15) : False := by
      subst u
      subst v
      exact no_square p q hne (h q hq _ hu) (h q hq _ hv)
    rcases h p hp x hx with h₁|h₁ <;> rcases h p hp y hy with h₂|h₂
    · exact h₁.trans h₂.symm
    · exact (hh x y hx hy h₁ h₂).elim
    · exact (hh y x hy hx h₂ h₁).elim
    · exact h₁.trans h₂.symm
  omega

variable {U : Fin 16 → ℕ}

private theorem ends (he : ∀ i j, U i ≤ U j + c i j)
    (i j : Fin 16) : U i ≤ U j + 2 ∨ (U i ≤ U j + 3 ∧ opposite i j) := by
  have hh := he i j
  rcases paths i j with h|⟨k,h₁,h₂⟩|⟨h,h'⟩
  · exact Or.inl (by omega)
  · have a := he i k
    have b := he k j
    exact Or.inl (by omega)
  · exact Or.inr ⟨by omega,h'⟩

end Hist
open Hist

theorem histogram {U : Fin 16 → ℕ} (h0 : ∃ i, U i = 0)
    (he : ∀ i j, U i ≤ U j + c i j) : Histogram U := by
  obtain ⟨z,hz⟩ := h0
  have height (i : Fin 16) : U i ≤ 3 := by
    rcases ends he i z with h|⟨h,_⟩ <;> omega
  let S := fun k : ℕ => univ.filter fun i : Fin 16 => U i = k
  have mem (i : Fin 16) (k : ℕ) : i ∈ S k ↔ U i = k := by simp [S]
  have pos : 0 < (S 0).card := card_pos.mpr ⟨z,(mem z 0).mpr hz⟩
  have dj (k l : ℕ) (h : k ≠ l) : Disjoint (S k) (S l) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact h (((mem x k).mp hx).symm.trans ((mem x l).mp hy))
  have low := card_union_of_disjoint (dj 0 1 (by decide))
  have high := card_union_of_disjoint (dj 2 3 (by decide))
  have total : (S 0).card + (S 1).card + (S 2).card + (S 3).card = 16 := by
    have hall : S 0 ∪ S 1 ∪ (S 2 ∪ S 3) = univ := by
      ext i
      have hi := height i
      simp only [mem_union,mem,mem_univ,iff_true]
      omega
    have hd : Disjoint (S 0 ∪ S 1) (S 2 ∪ S 3) := by
      apply disjoint_left.mpr
      intro i
      simp only [mem_union,mem]
      omega
    have h := congrArg Finset.card hall
    rw [card_union_of_disjoint hd,low,high,card_univ,Fintype.card_fin] at h
    omega
  have edge (i j : Fin 16) (h : arc i j) : U i ≤ U j + 1 :=
    (he i j).trans (Nat.add_le_add_left (step i j h) _)
  have bottom : apart (S 0) (S 2 ∪ S 3) := by
    intro i hi j hj h
    simp only [mem_union,mem] at hi hj
    have h' := edge i j h
    omega
  have top : apart (S 0 ∪ S 1) (S 3) := by
    intro i hi j hj h
    simp only [mem_union,mem] at hi hj
    have h' := edge i j h
    omega
  have hbot := separation bottom pos
  rw [high,show 16 - (S 0).card - ((S 2).card + (S 3).card) = (S 1).card by omega] at hbot
  refine ⟨height,pos,total,?_⟩
  change ((S 3).card = 0 ∧ ((S 2).card = 0 ∨ (S 0).card * (S 2).card ≤ (S 1).card^2)) ∨
    (0 < (S 3).card ∧ (S 0).card ≤ 2 ∧ (S 3).card ≤ 2 ∧ (S 0).card + (S 3).card ≤ 3 ∧
     2*(S 0).card+2 ≤ (S 1).card ∧ 2*(S 3).card+2 ≤ (S 2).card)
  by_cases h3 : (S 3).card = 0
  · rw [h3,add_zero] at hbot
    exact Or.inl ⟨h3,Or.inr hbot.1⟩
  have hp := Nat.pos_of_ne_zero h3
  have pair : ∀ i ∈ S 3, ∀ j ∈ S 0, opposite i j := by
    intro i hi j hj
    rw [mem] at hi hj
    rcases ends he i j with h|⟨_,h⟩
    · omega
    · exact h
  obtain ⟨h₀,h₃,hs⟩ := narrow pos hp pair
  have htop := separation top (by omega)
  rw [low,show 16 - ((S 0).card + (S 1).card) - (S 3).card = (S 2).card by omega] at htop
  exact Or.inr ⟨hp,h₀,h₃,hs,hbot.2.1 h₀,htop.2.2 hp h₃⟩

#print axioms histogram
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad
end
