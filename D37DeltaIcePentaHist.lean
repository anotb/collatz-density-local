module
public import D37DeltaIcePentaHistEnds

/-! Two cuts exclude price-one moves. Endpoints at distance three
also satisfy the translate intersection bounds. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Penta
open Finset Hist
set_option maxRecDepth 14000
set_option maxHeartbeats 3800000

theorem histogram {U : Fin 32 → ℕ} (h : ∃ i, U i = 0)
    (he : ∀ i j, U i ≤ U j + c i j) : Histogram U := by
  obtain ⟨z,hz⟩ := h
  have height (i : Fin 32) : U i ≤ 3 := by
    have := (ends he i z).1
    omega
  let S := fun k : ℕ => univ.filter fun i : Fin 32 => U i = k
  have mem (i : Fin 32) (k : ℕ) : i ∈ S k ↔ U i = k := by simp [S]
  have pos : 0 < (S 0).card := card_pos.mpr ⟨z,(mem z 0).mpr hz⟩
  have dj (k l : ℕ) (h : k ≠ l) : Disjoint (S k) (S l) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact h (((mem x k).mp hx).symm.trans ((mem x l).mp hy))
  have low := card_union_of_disjoint (dj 0 1 (by decide))
  have high := card_union_of_disjoint (dj 2 3 (by decide))
  have total : (S 0).card + (S 1).card + (S 2).card + (S 3).card = 32 := by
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
  have edge (i j : Fin 32) (h : arc i j) : U i ≤ U j + 1 :=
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

  have hbot := thirtyTwo _ _ bottom
  have htop := thirtyTwo _ _ top
  rw [high] at hbot
  rw [low] at htop
  have hend : (S 3).card ≤ g32 (S 0).card := by
    apply extreme
    intro i hi j hj
    rw [mem] at hi hj
    exact (ends he j i).2.resolve_left (by omega)
  exact ⟨height,pos,total,hbot,htop,hend⟩

#print axioms histogram
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Penta
end

