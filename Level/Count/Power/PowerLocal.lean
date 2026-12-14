module

public import Level.Count.Power.PowerLocalA
public import Level.Count.Power.PowerLocalB
public import Level.Count.Power.PowerLocalC
public import Level.Count.Power.PowerLocalD
public import Level.Count.Power.PowerLocalE
public import Level.Count.Power.PowerLocalF
public import Level.Count.Power.PowerLocalG
public import Level.Count.Power.PowerLocalH
public import Level.Count.Power.PowerLocalI
public import Level.Count.Power.PowerLocalJ
public import Level.Count.Power.PowerLocalK
public import Level.Count.Power.PowerLocalL
public import Level.Count.Power.PowerLocalM
public import Level.Count.Power.PowerLocalN
public import Level.Count.Power.PowerLocalO
public import Level.Count.Power.PowerLocalP
public import Level.Count.Power.PowerLocalQ
public import Level.Count.Power.PowerLocalR
public import Level.Count.Power.PowerLocalS

/-! # Complete local discounts from skip zero through skip 22 -/

@[expose] public section
namespace CollatzLocal.Narrow.PowerLocal
open CollatzPosDens

theorem verified : Tests := by
  intro u hu
  rcases show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨
      u = 8 ∨ u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 ∨ u = 14 ∨ u = 15 ∨
      u = 16 ∨ u = 17 ∨ u = 18 ∨ u = 19 ∨ u = 20 ∨ u = 21 ∨ u = 22 by omega with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,lift0⟩
  · exact ⟨_,lift1⟩
  · exact ⟨_,lift2⟩
  · exact ⟨_,lift3⟩
  · exact ⟨_,lift4⟩
  · exact ⟨_,lift5⟩
  · exact ⟨_,lift6⟩
  · exact ⟨_,lift7⟩
  · exact ⟨_,lift8⟩
  · exact ⟨_,lift9⟩
  · exact ⟨_,lift10⟩
  · exact ⟨_,lift11⟩
  · exact ⟨_,lift12⟩
  · exact ⟨_,lift13⟩
  · exact ⟨_,lift14⟩
  · exact ⟨_,lift15⟩
  · exact ⟨_,lift16⟩
  · exact ⟨_,lift17⟩
  · exact ⟨_,lift18⟩
  · exact ⟨_,lift19⟩
  · exact ⟨_,lift20⟩
  · exact ⟨_,lift21⟩
  · exact ⟨_,lift22⟩

theorem discount {s u : ℕ} {a : ℤ} (hs : 17 ≤ s) (ht : s ≤ 190) (hu : u ≤ 22)
    (ha : Odd a) (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s) :
    DiscountTest C 1 (delta s u) (2 ^ u * (a : ResidueGroup s)) :=
  verified.discount hs ht hu ha hb

theorem large {s u : ℕ} {a : ℤ} (hs : 30 ≤ s) (ht : s ≤ 190) (hu : u ≤ 22)
    (ha : Odd a) (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s) :
    DiscountTest C 1 ((target u : ℝ) / 1000) (2 ^ u * (a : ResidueGroup s)) := by
  rw [← delta_large hu hs]
  exact discount (by omega) ht hu ha hb

end CollatzLocal.Narrow.PowerLocal
end
