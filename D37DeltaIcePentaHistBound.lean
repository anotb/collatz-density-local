module
public import D37DeltaIcePentaHistType
public import D37DeltaQuadHistBound

/-! Directed separation by the binary generators. Splitting into parity
classes preserves the smaller generators. In the opposite direction
the unit steps give two perfect matchings between the classes. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Penta
namespace Hist
open Finset
set_option maxRecDepth 14000
set_option maxHeartbeats 8000000

variable {n : ℕ}

abbrev arc (i j : Fin n) : Prop :=
  Quad.Hist.arc i j ∨ (i.val+16)%n = j.val

def apart (A B : Finset (Fin n)) : Prop :=
  ∀ i ∈ B, ∀ j ∈ A, arc i j → False

def bound (n : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ A B : Finset (Fin n), apart A B → B.card ≤ f A.card

private def ev (i : Fin n) : Fin (2*n) := ⟨2*i.val,by omega⟩
private def od (i : Fin n) : Fin (2*n) := ⟨2*i.val+1,by omega⟩
private def rot (i : Fin n) : Fin n :=
  ⟨(i.val+1)%n,Nat.mod_lt _ ((Nat.zero_le i.val).trans_lt i.isLt)⟩

private def slice (f : Fin n → Fin (2*n)) (S : Finset (Fin (2*n))) :=
  univ.filter fun i => f i ∈ S

private theorem size (S : Finset (Fin n)) : S.card ≤ n := by
  simpa using (card_le_univ S)

private theorem split (S : Finset (Fin (2*n))) :
    S.card = (slice ev S).card + (slice od S).card := by
  have ev_inj : Function.Injective (@ev n) := by
    intro i j h
    have he : 2*i.val = 2*j.val := congrArg Fin.val h
    omega
  have od_inj : Function.Injective (@od n) := by
    intro i j h
    have he : 2*i.val+1 = 2*j.val+1 := congrArg Fin.val h
    omega
  have disj (A B : Finset (Fin n)) : Disjoint (A.image ev) (B.image od) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,hj⟩ := mem_image.mp hy
    have he : 2*j.val+1 = 2*i.val := congrArg Fin.val hj
    omega
  have full : (univ.image (@ev n) ∪ univ.image od) = univ := by
    refine eq_of_subset_of_card_le (subset_univ _) ?_
    rw [card_union_of_disjoint (disj _ _),card_image_of_injective _ ev_inj,
      card_image_of_injective _ od_inj]
    simp only [card_univ,Fintype.card_fin]
    omega
  have he : S = ((univ.image ev ∪ univ.image od).filter fun i => i ∈ S) := by
    rw [full]
    ext i
    simp
  conv_lhs => rw [he,filter_union,filter_image,filter_image,
    card_union_of_disjoint (disj _ _),card_image_of_injective _ ev_inj,
    card_image_of_injective _ od_inj]
  rfl

private theorem matching {S T : Finset (Fin n)} (f : Fin n → Fin n)
    (hi : ∀ i j, f i = f j → i = j) (h : ∀ i ∈ S, f i ∈ T → False) :
    S.card ≤ n-T.card := by
  have hd : Disjoint (S.image f) T := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact h i hi hx'
  have hc := size (S.image f ∪ T)
  rw [card_union_of_disjoint hd,card_image_of_injective _ (fun _ _ => hi _ _)] at hc
  omega

private def bridges (n : ℕ) : Prop :=
  (∀ i j : Fin n, Quad.Hist.arc i j → arc (ev i) (ev j)) ∧
  (∀ i j : Fin n, Quad.Hist.arc i j → arc (od i) (od j)) ∧
  (∀ i : Fin n, arc (ev i) (od i)) ∧
  (∀ i : Fin n, arc (od i) (ev (rot i))) ∧
  (∀ i j : Fin n, rot i = rot j → i = j)

private def prices (n : ℕ) (f g : ℕ → ℕ) : Prop :=
  ∀ i j : Fin (n+1),
    min (f i.val) (n-j.val) + min (f j.val) (n-i.val) ≤ g (i.val+j.val)

private theorem doubled {f g : ℕ → ℕ} (h : Quad.Hist.bound n f)
    (hc : bridges n) (hp : prices n f g) : bound (2*n) g := by
  intro A B hab
  obtain ⟨he,ho,h₁,h₂,hr⟩ := hc
  have u := h (slice ev A) (slice ev B) (by
    intro i hi j hj hstep
    exact hab _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2 (he i j hstep))
  have v := h (slice od A) (slice od B) (by
    intro i hi j hj hstep
    exact hab _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2 (ho i j hstep))
  have u' : (slice ev B).card ≤ n-(slice od A).card := by
    refine matching id (fun _ _ h => h) ?_
    intro i hi hj
    exact hab _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2 (h₁ i)
  have v' : (slice od B).card ≤ n-(slice ev A).card := by
    refine matching rot hr ?_
    intro i hi hj
    exact hab _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2 (h₂ i)
  rw [split A,split B]
  exact (Nat.add_le_add (le_min u u') (le_min v v')).trans
    (hp ⟨_,Nat.lt_succ_of_le (size (slice ev A))⟩ ⟨_,Nat.lt_succ_of_le (size (slice od A))⟩)

theorem thirtyTwo : bound 32 f32 :=
  doubled Quad.Hist.sixteen (by unfold bridges; decide +kernel)
    (by unfold prices; decide +kernel)

#print axioms thirtyTwo
end Hist
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Penta
end
