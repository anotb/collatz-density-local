module

public import Level.Family.SproutStep

/-!
# Disjoint sets of starts above sibling nodes

A start belongs to the branch at x when its accelerated orbit hits x
before any smaller value. An increasing inverse step embeds a child
branch into the parent branch. At the first visit to the parent the
immediately preceding state is unique, so sibling branches are disjoint.
-/

@[expose] public section
namespace CollatzLocal.Sprout

open Finset CollatzLocal.Five

structure Hit (x n i : ℕ) : Prop where
  reaches : collatzAccel^[i] n = x
  above : ∀ j < i, x < collatzAccel^[j] n

open Classical in
noncomputable def branch (N x : ℕ) : Finset ℕ :=
  (clockBand N).filter fun n => ∃ i, Hit x n i

variable {N x y z n i j e f : ℕ}

theorem Hit.self (n : ℕ) : Hit n n 0 := ⟨rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem Hit.unique (a : Hit x n i) (b : Hit x n j) : i = j :=
  le_antisymm (le_of_not_gt fun h => (a.above j h).ne b.reaches.symm)
    (le_of_not_gt fun h => (b.above i h).ne a.reaches.symm)

theorem Hit.extend (h : Hit y n i) (s : Step x e y) (hx : Odd x) : Hit x n (i + 1) := by
  have hxy := s.grows hx.pos
  refine ⟨?_, fun j hj => ?_⟩
  · rw [Function.iterate_succ_apply', h.reaches, s.parent hx]
  · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hji | rfl
    · exact hxy.trans (h.above j hji)
    · rwa [h.reaches]

theorem mem_branch : n ∈ branch N x ↔ n ∈ clockBand N ∧ ∃ i, Hit x n i := by
  classical
  rw [branch, mem_filter]

theorem branch_subset (N x : ℕ) : branch N x ⊆ clockBand N :=
  fun _ h => (mem_branch.mp h).1

theorem Step.subset (s : Step x e y) (hx : Odd x) : branch N y ⊆ branch N x := by
  intro n hn
  obtain ⟨hb, i, hi⟩ := mem_branch.mp hn
  exact mem_branch.mpr ⟨hb, i + 1, hi.extend s hx⟩

theorem Step.disjoint (a : Step x e y) (b : Step x f z) (hx : Odd x) (hyz : y < z) :
    Disjoint (branch N y) (branch N z) := by
  refine disjoint_left.mpr fun n hn hn' => ?_
  obtain ⟨_, i, hi⟩ := mem_branch.mp hn
  obtain ⟨_, j, hj⟩ := mem_branch.mp hn'
  have he := Nat.succ.inj ((hi.extend a hx).unique (hj.extend b hx))
  subst j
  exact hyz.ne (hi.reaches.symm.trans hj.reaches)

/-- The four children may be counted simultaneously, even if the
paths in different branches have different lengths. -/
theorem four_count (N : ℕ) {a b c d u v : ℕ} (hx : Odd x)
    (ha : Step x e a) (hb : Step x f b) (hc : Step x u c) (hd : Step x v d)
    (hef : e < f) (hfu : f < u) (huv : u < v) :
    (branch N a).card + (branch N b).card + (branch N c).card + (branch N d).card ≤
      (branch N x).card := by
  have hab := ha.ordered hb hx.pos hef
  have hbc := hb.ordered hc hx.pos hfu
  have hcd := hc.ordered hd hx.pos huv
  have hsub : (branch N a ∪ branch N b) ∪ (branch N c ∪ branch N d) ⊆ branch N x :=
    union_subset (union_subset (ha.subset hx) (hb.subset hx))
      (union_subset (hc.subset hx) (hd.subset hx))
  have hdis : Disjoint (branch N a ∪ branch N b) (branch N c ∪ branch N d) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr
      ⟨ha.disjoint hc hx (hab.trans hbc), ha.disjoint hd hx (hab.trans (hbc.trans hcd))⟩,
      disjoint_union_right.mpr ⟨hb.disjoint hc hx hbc, hb.disjoint hd hx (hbc.trans hcd)⟩⟩
  have h := card_le_card hsub
  rw [card_union_of_disjoint hdis, card_union_of_disjoint (ha.disjoint hb hx hab),
    card_union_of_disjoint (hc.disjoint hd hx hcd), ← Nat.add_assoc] at h
  exact h

end CollatzLocal.Sprout
end
