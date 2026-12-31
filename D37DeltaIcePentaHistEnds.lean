module
public import D37DeltaIcePentaHistBound

/-! The far changes are 7, 11, 15, 19, 21, 22, 27, 29, 30 and 31.
Three chosen endpoints constrain the other class to a triple
intersection of translates of those ten changes. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Penta.Hist
open Finset
set_option maxRecDepth 22000
set_option maxHeartbeats 11000000

abbrev far (x : Fin 32) : Prop := (0xe8688880 >>> x.val)%2 = 1

private def common (x y : Fin 32) : Finset (Fin 32) :=
  univ.filter fun t => far t ∧ far (x+t) ∧ far (y+t)

private theorem ten : (common 0 0).card ≤ 10 := by decide +kernel

private theorem six : ∀ x : Fin 32, x ≠ 0 → (common x x).card ≤ 6 := by decide +kernel

private theorem four : ∀ x y : Fin 32, x ≠ 0 → y ≠ 0 → x ≠ y →
    (common x y).card ≤ 4 := by decide +kernel

private def narrow (a b : ℕ) : Prop :=
  (0 < a → b ≤ 10) ∧ (1 < a → b ≤ 6) ∧ (2 < a → b ≤ 4)

private theorem limits {A B : Finset (Fin 32)}
    (h : ∀ i ∈ A, ∀ j ∈ B, far (i+j)) : narrow A.card B.card := by
  have count {a b d : Fin 32} (ha : a ∈ A) (hb : b ∈ A) (hd : d ∈ A) :
      B.card ≤ (common (b-a) (d-a)).card := by
    apply card_le_card_of_injOn (fun j => a+j)
    · intro j hj
      apply mem_filter.mpr
      rw [← add_assoc,sub_add_cancel,← add_assoc,sub_add_cancel]
      exact ⟨mem_univ _,h a ha j hj,h b hb j hj,h d hd j hj⟩
    · intro x _ y _ e
      exact add_left_cancel e
  refine ⟨?_,?_,?_⟩
  · intro hp
    obtain ⟨a,ha⟩ := card_pos.mp hp
    have ht := count ha ha ha
    rw [sub_self] at ht
    exact ht.trans ten
  · intro hp
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hp
    exact (count ha hb hb).trans (six _ (sub_ne_zero.mpr hab.symm))
  · intro hp
    obtain ⟨a,ha,b,hb,d,hd,hab,had,hbd⟩ := two_lt_card.mp hp
    exact (count ha hb hd).trans (four _ _ (sub_ne_zero.mpr hab.symm)
      (sub_ne_zero.mpr had.symm) (fun e => hbd (sub_left_inj.mp e)))

theorem extreme {A B : Finset (Fin 32)}
    (h : ∀ i ∈ A, ∀ j ∈ B, far (i-j)) : B.card ≤ g32 A.card := by
  have h' : ∀ i ∈ A, ∀ j ∈ B.image Neg.neg, far (i+j) := by
    intro i hi j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    rw [← sub_eq_add_neg]
    exact h i hi k hk
  have hab := limits h'
  have hba := limits (A:=B.image Neg.neg) (B:=A) (fun j hj i hi => by
    rw [add_comm]; exact h' i hi j hj)
  rw [card_image_of_injective _ neg_injective] at hab hba
  have tab : ∀ a b : Fin 33,
      narrow a.val b.val → narrow b.val a.val → b.val ≤ g32 a.val := by
    unfold narrow
    decide +kernel
  have size (s : Finset (Fin 32)) : s.card < 33 := by
    exact Nat.lt_succ_of_le (by simpa using card_le_univ s)
  exact tab ⟨_,size A⟩ ⟨_,size B⟩ hab hba

theorem step : ∀ i j : Fin 32, arc i j → c i j ≤ 1 := by decide +kernel

private def first (i j : Fin 32) : Fin 32 :=
  let t := delta i.val j.val
  if t = 12 then i+4 else if t = 6 ∨ t = 10 then i+2 else
  if t = 9 ∨ 3 < c i j then i+1 else i

private def second (i j : Fin 32) : Fin 32 :=
  if delta i.val j.val = 11 then i+3 else first i j

private def distance (i j : Fin 32) : ℕ :=
  c i (first i j) + c (first i j) (second i j) + c (second i j) j

private theorem paths : ∀ i j : Fin 32,
    distance i j ≤ 3 ∧ (distance i j ≤ 2 ∨ far (j-i)) := by decide +kernel

theorem ends {U : Fin 32 → ℕ} (he : ∀ i j, U i ≤ U j + c i j) (i j : Fin 32) :
    U i ≤ U j + 3 ∧ (U i ≤ U j + 2 ∨ far (j-i)) := by
  have a := he i (first i j)
  have b := he (first i j) (second i j)
  have d := he (second i j) j
  obtain ⟨hu,hv⟩ := paths i j
  unfold distance at hu hv
  exact ⟨by omega, hv.imp_left fun _ => by omega⟩

#print axioms extreme
#print axioms ends
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Penta.Hist
end
