module

public import DensityCarry

/-! Exact forward mark counts from a valid inverse word and its suffixes. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port

open Finset _root_.CollatzLocal.Five CollatzPosDens.Level.FixedTime Gap

variable {n s i j : ℕ} {u v : BWord}

/-- The head of an inverse word is the final forward step. -/
theorem marks_bsrc (hn : 1 ≤ n) (h : bsrc v n = s) :
    marks s v.length = ones v := by
  induction v generalizing n with
  | nil => rfl
  | cons b v ih =>
    obtain ⟨k, hk, hk1, h0, h1⟩ := bsrc_cons_nat hn h
    rw [List.length_cons, marks, tmap_iterate_of_bsrc hk1 hk, ih hk1 hk]
    cases b
    · have := h0 rfl
      rw [ite_eq_left (by omega)]
      simp [ones]
    · have := h1 rfl
      rw [ite_eq_right (by omega)]
      simp [ones]

/-- Integrality at the end of the whole word suffices for each suffix. -/
theorem marks_bsrc_suffix (hn : 1 ≤ n) (h : bsrc (u ++ v) n = s) :
    marks s v.length = ones v := by
  induction u generalizing n with
  | nil => exact marks_bsrc hn h
  | cons b u ih =>
    rw [List.cons_append] at h
    obtain ⟨k, hk, hk1, _, _⟩ := bsrc_cons_nat hn h
    exact ih hk1 hk

theorem marks_suffix_valid (hn : 1 ≤ n) (h : BValid (n : ℚ) (u ++ v)) :
    marks (clockSrc n (u ++ v)) v.length = ones v :=
  marks_bsrc_suffix hn (clockSrc_eq hn h)

/-- Length and number of marks of a terminal subword. -/
def LayoutEnd (w : BWord) (len cnt : ℕ) : Prop :=
  ∃ a b : BWord, w = a ++ b ∧ b.length = len ∧ ones b = cnt

theorem LayoutEnd.marks (he : LayoutEnd v i j) (hn : 1 ≤ n)
    (h : bsrc (u ++ v) n = s) : Gap.marks s i = j := by
  obtain ⟨a,b,rfl,rfl,rfl⟩ := he
  rw [← List.append_assoc] at h
  exact marks_bsrc_suffix hn h

/-- Compressed opening data sufficient for the three mark caps. -/
def LayoutShape (v : BWord) : Prop :=
  v.length = 17757 ∧ ones v = 531 ∧
    ∃ a b c : BWord, v = a ++ b ++ c ∧ b.length = 1164 ∧ ones b = 39 ∧
      c.length = 543 ∧ ones c = 11

/-- Inverse order. The last four words are the ordered rank-15 extension. -/
def LayoutBlocks (v : BWord) : Prop :=
  ∃ a b c d e f g h : BWord, v = a ++ b ++ c ++ d ++ e ++ f ++ g ++ h ∧
    a.length = 16050 ∧ ones a = 481 ∧
    b.length = 191 ∧ ones b = 10 ∧
    c.length = 302 ∧ ones c = 12 ∧
    d.length = 471 ∧ ones d = 13 ∧
    e.length = 200 ∧ ones e = 4 ∧
    f.length = 227 ∧ ones f = 4 ∧
    g.length = 141 ∧ ones g = 3 ∧
    h.length = 175 ∧ ones h = 4

theorem LayoutBlocks.shape (he : LayoutBlocks v) : LayoutShape v := by
  obtain ⟨a,b,c,d,e,f,g,h,rfl,al,ao,bl,bo,cl,co,dl,do',el,eo,fl,fo,gl,go,hl,ho⟩ := he
  refine ⟨?_,?_,a,b ++ c ++ d ++ e,f ++ g ++ h,?_,?_,?_,?_,?_⟩
  all_goals simp_all only [List.length_append, ones_append, List.append_assoc]

theorem LayoutBlocks.ends (he : LayoutBlocks v) :
    LayoutEnd v 316 7 ∧ LayoutEnd v 175 4 := by
  obtain ⟨a,b,c,d,e,f,g,h,rfl,_,_,_,_,_,_,_,_,_,_,_,_,gl,go,hl,ho⟩ := he
  refine ⟨⟨a ++ b ++ c ++ d ++ e ++ f,g ++ h,?_,?_,?_⟩,
    ⟨a ++ b ++ c ++ d ++ e ++ f ++ g,h,rfl,hl,ho⟩⟩
  · simp only [List.append_assoc]
  · rw [List.length_append, gl, hl]
  · rw [ones_append, go, ho]

theorem LayoutShape.exact_marks (he : LayoutShape v) (hn : 1 ≤ n)
    (h : bsrc (u ++ v) n = s) :
    marks s 17757 = 531 ∧ marks s 1707 = 50 ∧ marks s 543 = 11 := by
  obtain ⟨len,cnt,a,b,c,rfl,bl,bo,cl,co⟩ := he
  have h1 := marks_bsrc_suffix hn h
  rw [len,cnt] at h1
  rw [← List.append_assoc, ← List.append_assoc] at h
  have h3 := marks_bsrc_suffix hn h
  rw [cl,co] at h3
  rw [List.append_assoc (u ++ a)] at h
  have h2 := marks_bsrc_suffix hn h
  rw [List.length_append,bl,cl,ones_append,bo,co] at h2
  exact ⟨h1,h2,h3⟩

theorem blocks_marks (he : LayoutBlocks v) (hn : 1 ≤ n)
    (h : bsrc (u ++ v) n = s) :
    marks s 17757 = 531 ∧ marks s 1707 = 50 ∧ marks s 543 = 11 ∧
    marks s 316 = 7 ∧ marks s 175 = 4 := by
  obtain ⟨a,b,c⟩ := he.shape.exact_marks hn h
  exact ⟨a,b,c,he.ends.1.marks hn h,he.ends.2.marks hn h⟩

/-- The opening length and rank supply the ticket's final weight. -/
theorem LayoutShape.price (he : LayoutShape v) : 1 ≤ (2 : ℚ)^16916 * bwt v := by
  rw [bwt, he.1, he.2.1, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul, mul_comm]
  simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using
    (Nat.cast_le (α := ℚ)).mpr DensityCarry.opening_price

theorem LayoutShape.cap (he : LayoutShape v) (hc : ones u ≤ 6881) :
    ones (u ++ v) ≤ 7412 := by
  rw [ones_append, he.2.1]
  exact Nat.add_le_add_right hc 531

variable {S : Finset ℕ} {W : ℕ → Finset BWord} {q : ℕ → BWord → BWord}
variable {T R F H K a b c : ℕ}

theorem layout_of_offers (o : Offers S W q T R F H K a b c)
    (h : ∀ p ∈ S.sigma W, LayoutShape (q p.1 p.2)) :
    DensityCarry.Layout (S.sigma W) q 17757 531 := by
  intro p hp
  obtain ⟨m₁,m₂,m₃⟩ := (h p hp).exact_marks
    (o.source _ (mem_sigma.mp hp).1).2.2.1.pos (o.spec hp)
  exact ⟨m₁.le,m₂.le,m₃.le⟩

theorem blocks_layout (o : Offers S W q T R F H K a b c)
    (h : ∀ p ∈ S.sigma W, LayoutBlocks (q p.1 p.2)) :
    DensityCarry.Layout (S.sigma W) q 17757 531 :=
  layout_of_offers o fun p hp => (h p hp).shape

theorem blocks_exclusion_marks (o : Offers S W q T R F H K a b c)
    (h : ∀ p ∈ S.sigma W, LayoutBlocks (q p.1 p.2)) :
    ∀ p ∈ S.sigma W, 7 ≤ marks (recv q p) 316 ∧ marks (recv q p) 543 ≤ 11 := by
  intro p hp
  obtain ⟨_,_,m₃,m₄,_⟩ := blocks_marks (h p hp)
    (o.source _ (mem_sigma.mp hp).1).2.2.1.pos (o.spec hp)
  exact ⟨m₄.ge,m₃.le⟩

#print axioms marks_bsrc
#print axioms marks_bsrc_suffix
#print axioms marks_suffix_valid
#print axioms LayoutEnd.marks
#print axioms LayoutBlocks.shape
#print axioms LayoutBlocks.ends
#print axioms LayoutShape.exact_marks
#print axioms blocks_marks
#print axioms LayoutShape.price
#print axioms LayoutShape.cap
#print axioms layout_of_offers
#print axioms blocks_layout
#print axioms blocks_exclusion_marks

end CollatzLocal.Narrow.DensityRoute.Port
end
