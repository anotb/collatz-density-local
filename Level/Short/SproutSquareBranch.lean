module

public import Level.Short.SproutSquareClock

/-!
# Counting a second possible branch at a direct child

Group starts by their immediate predecessor at the first visit to x.
The class for y contains the whole branch at y. When a further letter
of exponent 1 is possible, its branch lies in the same class and is
disjoint from the branch at y. It arrives at y from below.
-/

@[expose] public section
namespace CollatzLocal.Sprout.Square

open Finset

open Classical in
noncomputable def side (N x y : ℕ) : Finset ℕ :=
  (branch N x).filter fun n => ∃ i, Hit x n (i + 1) ∧ collatzAccel^[i] n = y

variable {x y z e f N n i : ℕ}

private theorem mem_side : n ∈ side N x y ↔
    n ∈ branch N x ∧ ∃ i, Hit x n (i + 1) ∧ collatzAccel^[i] n = y := by
  classical
  rw [side, mem_filter]

private theorem side_sub : side N x y ⊆ branch N x := fun _ h => (mem_side.mp h).1

private theorem side_disjoint (h : y < z) : Disjoint (side N x y) (side N x z) := by
  refine disjoint_left.mpr fun n hn hn' => ?_
  obtain ⟨_, i, hi, ha⟩ := mem_side.mp hn
  obtain ⟨_, j, hj, hb⟩ := mem_side.mp hn'
  have := Nat.succ.inj (hi.unique hj)
  subst j
  exact h.ne (ha.symm.trans hb)

private theorem direct (s : Letter x e y) (hx : Paced x) (h : Hit y n i) :
    Hit x n (i + 1) := by
  have hxy := s.grows hx.1
  refine ⟨?_, fun j hj => ?_⟩
  · rw [Function.iterate_succ_apply', h.reaches, s.parent hx.2.1]
  · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hji | rfl
    · exact hxy.trans (h.above j hji)
    · rwa [h.reaches]

private theorem paired (s : Letter x e y) (hx : Paced x) (he : Extra e y)
    (h : Hit (2 * y / 3) n i) :
    Hit x n (i + 1 + 1) ∧ collatzAccel^[i + 1] n = y := by
  have hxy := s.grows hx.1
  have hxz := s.pair_grows hx.1 he
  have hp : collatzAccel^[i + 1] n = y := by
    rw [Function.iterate_succ_apply', h.reaches, extra_parent he s.odd]
  refine ⟨⟨?_, fun j hj => ?_⟩, hp⟩
  · rw [Function.iterate_succ_apply', hp, s.parent hx.2.1]
  · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hji | rfl
    · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hji) with hji' | rfl
      · exact hxz.trans (h.above j hji')
      · rwa [h.reaches]
    · rwa [hp]

private theorem direct_sub (s : Letter x e y) (hx : Paced x) :
    branch N y ⊆ side N x y := by
  intro n hn
  obtain ⟨hb, i, hi⟩ := mem_branch.mp hn
  have h := direct s hx hi
  exact mem_side.mpr ⟨mem_branch.mpr ⟨hb, i + 1, h⟩, i, h, hi.reaches⟩

private theorem pair_sub (s : Letter x e y) (hx : Paced x) (he : Extra e y) :
    branch N (2 * y / 3) ⊆ side N x y := by
  intro n hn
  obtain ⟨hb, i, hi⟩ := mem_branch.mp hn
  obtain ⟨h, hp⟩ := paired s hx he hi
  exact mem_side.mpr ⟨mem_branch.mpr ⟨hb, i + 1 + 1, h⟩, i + 1, h, hp⟩

private theorem pair_disjoint (s : Letter x e y) (hx : Paced x) (he : Extra e y) :
    Disjoint (branch N y) (branch N (2 * y / 3)) := by
  refine disjoint_left.mpr fun n hn hn' => ?_
  obtain ⟨_, i, hi⟩ := mem_branch.mp hn
  obtain ⟨_, j, hj⟩ := mem_branch.mp hn'
  have hij := Nat.succ.inj ((direct s hx hi).unique (paired s hx he hj).1)
  have h := hi.above j (by omega)
  rw [hj.reaches] at h
  omega

theorem direct_count (N : ℕ) (s : Letter x e y) (hx : Paced x) :
    (branch N y).card ≤ (side N x y).card := card_le_card (direct_sub s hx)

theorem pair_count (N : ℕ) (s : Letter x e y) (hx : Paced x) (he : Extra e y) :
    (branch N y).card + (branch N (2 * y / 3)).card ≤ (side N x y).card := by
  rw [← card_union_of_disjoint (pair_disjoint s hx he)]
  exact card_le_card (union_subset (direct_sub s hx) (pair_sub s hx he))

theorem side_count (N : ℕ) {a b c d u v : ℕ} (hx : Paced x)
    (ha : Letter x e a) (hb : Letter x f b) (hc : Letter x u c) (hd : Letter x v d)
    (hef : e < f) (hfu : f < u) (huv : u < v) :
    (side N x a).card + (side N x b).card + (side N x c).card + (side N x d).card ≤
      (branch N x).card := by
  have hab := ha.ordered hb hx.1 hef
  have hbc := hb.ordered hc hx.1 hfu
  have hcd := hc.ordered hd hx.1 huv
  have hsub : (side N x a ∪ side N x b) ∪ (side N x c ∪ side N x d) ⊆ branch N x :=
    union_subset (union_subset side_sub side_sub) (union_subset side_sub side_sub)
  have hdis : Disjoint (side N x a ∪ side N x b) (side N x c ∪ side N x d) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr
      ⟨side_disjoint (hab.trans hbc), side_disjoint (hab.trans (hbc.trans hcd))⟩,
      disjoint_union_right.mpr ⟨side_disjoint hbc, side_disjoint (hbc.trans hcd)⟩⟩
  have h := card_le_card hsub
  rw [card_union_of_disjoint hdis, card_union_of_disjoint (side_disjoint hab),
    card_union_of_disjoint (side_disjoint hcd), ← Nat.add_assoc] at h
  exact h

end CollatzLocal.Sprout.Square
end
