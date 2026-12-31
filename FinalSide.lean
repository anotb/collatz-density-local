module
public import BandCount

/-!
# Continuing the unit side almost to the next sibling

If the side through z has no landing just before its next sibling,
either z or its own first child is divisible by three. In that case
the price of the parent is at most three quarters of the cap.
-/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Close
open Rise FourRoute FourRoute.Ten.Tree Finset Five Sprout Sprout.Square
open CollatzPosDens.Level.FixedTime

set_option maxHeartbeats 1400000
variable {c y N m n f : ℕ} {p : Prices m n} {w : ℕ → ℕ → ℕ}

structure Discount (p : Prices m n) : Prop where
  left : p.a ≤ 77846282
  side : p.b ≤ 209379655

theorem empty_price (q : Discount p) (t : Offer p w f) (h : Active c y)
    (stop : c=0 ∨ y%3=0) : 100*w c y ≤ 29*134217727 := by
  have paid := t.allowed c y h.1
  have upper := Nat.mul_le_mul q.left (t.bound (min 13 (c+2)) (4*y+1) (min_le_left ..))
  unfold bill at paid
  rcases stop with hc|hy
  · rw [ite_eq_left hc,add_zero] at paid
    omega
  simp only [hy,show (0:ℕ) ≠ 1 by decide,show (0:ℕ) ≠ 2 by decide,
    ite_false,ite_self,add_zero] at paid
  omega

private theorem small_price (q : Discount p) (t : Offer p w f) (h : Active c y)
    (hc : 1 ≤ c) (hy : y%3=1) :
    100*w c y ≤ 29*134217727+84*w c (child y 2) := by
  have paid := t.allowed c y h.1
  have upper := Nat.mul_le_mul q.left (t.bound (min 13 (c+2)) (4*y+1) (min_le_left ..))
  have h₅ : 5 ≤ y := by have := h.2.1; have := Nat.odd_iff.mp h.2.2.1; omega
  have lower : 160 ≤ 10*(3*y+1) := by omega
  have side : quote p.b y ≤ 225485783 := by
    have smaller := Nat.div_le_div_left (a:=9*p.b) lower (by decide : 0 < 160)
    have := q.side
    unfold quote
    omega
  have more := Nat.mul_le_mul_right (w c (child y 2)) side
  have eq := relation_one hy
  unfold bill at paid
  rw [ite_eq_right (by omega : c ≠ 0),ite_eq_left hy,show (4*y-1)/3 = child y 2 by omega] at paid
  omega

private theorem side_two (h : Active c y) (hc : 1 ≤ c) (hy : y%3=2)
    (hl : 3*y ≤ N) (hu : N ≤ 4*y+1) : 0 < (family N y).card := by
  have := h.2.1
  have s : Letter y 3 ((8*y-1)/3) := ⟨by decide,by omega⟩
  exact card_pos.mpr ⟨(8*y-1)/3,mem_family.mpr
    ⟨((h.paced hc).advance s).mem_band (by omega) (by omega),1,0,s.parent h.2.2.1⟩⟩

private theorem last_unit (h : Active c y) (hc : 1 ≤ c) (hy : y%3≠0)
    (hl : 3*y ≤ N) (hu : N ≤ 3*y+2) : 0 < (family N y).card := by
  rcases show y%3=1 ∨ y%3=2 by omega with hx|hx
  · have eq := relation_one hx
    have : 5 ≤ y := by have := h.2.1; have := Nat.odd_iff.mp h.2.2.1; omega
    exact card_pos.mpr ⟨child y 2,mem_family.mpr
      ⟨((h.one hc hx).paced hc).mem_band (by omega) (by omega),1,0,Renew.step_one h.2.2.1 hx⟩⟩
  exact side_two h hc hx hl (by have := h.2.1; omega)

theorem side_alternative (q : Discount p) (t : Offer p w f) (h : Active c y)
    (hc : 1 ≤ c) (hy : y%3=1) (hl : 4*y+1 < N) :
    0 < (family N (child y 2)).card ∨
      (3*(3*N) ≤ 16*(3*y+1) ∧ 4*w c y ≤ 3*134217727) := by
  have z := h.one hc hy
  have hz := relation_one hy
  rcases lt_or_ge (4*child y 2+1) N with hi|hi
  · exact Or.inl (available z hi)
  have py := small_price q t h hc hy
  rcases show child y 2 % 3 = 0 ∨ child y 2 % 3 = 1 ∨ child y 2 % 3 = 2 by omega with hm|hm|hm
  · have := empty_price q t z (Or.inr hm)
    exact Or.inr ⟨by omega,by omega⟩
  · have a := z.one hc hm
    have ha := relation_one hm
    by_cases early : N < 3*child (child y 2) 2
    · exact Or.inl (card_pos.mpr ⟨child (child y 2) 2,mem_family.mpr
        ⟨(a.paced hc).mem_band early (by omega),1,0,Renew.step_one z.2.2.1 hm⟩⟩)
    by_cases dead : child (child y 2) 2 % 3 = 0
    · have pz := small_price q t z hc hm
      have := empty_price q t a (Or.inr dead)
      exact Or.inr ⟨by omega,by omega⟩
    have hg := last_unit a hc dead (by omega : 3*child (child y 2) 2 ≤ N) (by omega)
    exact Or.inl (hg.trans_le ((Nat.le_add_left ..).trans (split_one N z hm)))
  exact Or.inl (side_two z hc hm (by omega) hi)

#print axioms empty_price
#print axioms side_alternative
end CollatzLocal.Narrow.RangePlus.Close
end
