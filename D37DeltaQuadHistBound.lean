module
public import D37DeltaQuadType

/-! Directed separation by the binary generators. Splitting into parity
classes preserves the smaller generators. In the opposite direction
the unit steps give two perfect matchings between the classes. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad
namespace Hist
open Finset
set_option maxRecDepth 14000
set_option maxHeartbeats 3800000

variable {n : ℕ}

/-- At every size used here the four powers reduce to the desired
generators and zero. Include zero explicitly for the final size. -/
abbrev arc (i j : Fin n) : Prop :=
  i = j ∨ (i.val+1)%n = j.val ∨ (i.val+2)%n = j.val ∨
  (i.val+4)%n = j.val ∨ (i.val+8)%n = j.val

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
  (∀ i j : Fin n, arc i j → arc (ev i) (ev j)) ∧
  (∀ i j : Fin n, arc i j → arc (od i) (od j)) ∧
  (∀ i : Fin n, arc (ev i) (od i)) ∧
  (∀ i : Fin n, arc (od i) (ev (rot i))) ∧
  (∀ i j : Fin n, rot i = rot j → i = j)

private def prices (n : ℕ) (f g : ℕ → ℕ) : Prop :=
  ∀ i j : Fin (n+1),
    min (f i.val) (n-j.val) + min (f j.val) (n-i.val) ≤ g (i.val+j.val)

private theorem doubled {f g : ℕ → ℕ} (h : bound n f)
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

private def f₁ : ℕ → ℕ | 0 => 1 | _ => 0
private def f₂ : ℕ → ℕ | 0 => 2 | _ => 0
private def f₄ : ℕ → ℕ | 0 => 4 | 1 => 1 | _ => 0
private def f₈ : ℕ → ℕ
  | 0 => 8 | 1 => 4 | 2 => 2 | 3 => 1 | 4 => 1 | _ => 0
def f₁₆ : ℕ → ℕ
  | 0 => 16 | 1 => 11 | 2 => 8 | 3 => 6 | 4 => 5 | 5 => 5
  | 6 => 3 | 7 => 2 | 8 => 2 | 9 => 1 | 10 => 1 | 11 => 1 | _ => 0

private theorem one : bound 1 f₁ := by
  intro A B h
  by_cases ha : A.card = 0
  · rw [ha]
    exact size B
  have hb : B.card = 0 := by
    by_contra hn
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
    obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_ne_zero ha)
    exact h i hi j hj (Or.inl (Subsingleton.elim i j))
  rw [hb]
  exact Nat.zero_le _

private theorem two : bound 2 f₂ :=
  doubled one (by unfold bridges; decide +kernel) (by unfold prices; decide +kernel)

private theorem four : bound 4 f₄ :=
  doubled two (by unfold bridges; decide +kernel) (by unfold prices; decide +kernel)

private theorem eight : bound 8 f₈ :=
  doubled four (by unfold bridges; decide +kernel) (by unfold prices; decide +kernel)

theorem sixteen : bound 16 f₁₆ :=
  doubled eight (by unfold bridges; decide +kernel) (by unfold prices; decide +kernel)

theorem separation {A B : Finset (Fin 16)} (h : apart A B) (ha : 0 < A.card) :
    A.card * B.card ≤ (16-A.card-B.card)^2 ∧
    (A.card ≤ 2 → 2*A.card+2 ≤ 16-A.card-B.card) ∧
    (0 < B.card → B.card ≤ 2 → 2*B.card+2 ≤ 16-A.card-B.card) := by
  have price : ∀ i j : Fin 17, 0 < i.val → j.val ≤ f₁₆ i.val →
      i.val * j.val ≤ (16-i.val-j.val)^2 ∧
      (i.val ≤ 2 → 2*i.val+2 ≤ 16-i.val-j.val) ∧
      (0 < j.val → j.val ≤ 2 → 2*j.val+2 ≤ 16-i.val-j.val) := by decide +kernel
  exact price ⟨_,Nat.lt_succ_of_le (size A)⟩ ⟨_,Nat.lt_succ_of_le (size B)⟩ ha (sixteen A B h)

#print axioms sixteen
#print axioms separation
end Hist
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad
end
