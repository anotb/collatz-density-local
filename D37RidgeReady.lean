module
public import D37RidgeRoute
public import PlusSeal
public import D37RelayFlow
public import D37ShortAge
public import D37DurationFloor

/-! The seventeen-trit renewal weights pay the same terminal charge at a later age. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.RidgeCount
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime
open Source.Contact.Ridge
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option exponentiation.threshold 500000

theorem small : Small := _root_.CollatzLocal.ShortAge.low

theorem available : ∃ w, Growth.Support w := by
  obtain ⟨w,t,lo,hi⟩ := _root_.CollatzLocal.Narrow.RangePlus.supported
  refine ⟨w,lo,hi,?_⟩
  intro i y h
  obtain ⟨h₀,h₁,h₂⟩ := t.rows i (y/3) h
  rcases (show y%3=0 ∨ y%3=1 ∨ y%3=2 by omega) with hy|hy|hy
  · rw [show 3*(y/3)=y by omega,show 12*(y/3)+1=4*y+1 by omega] at h₀
    rw [ite_eq_right (show ¬ (y%3≠0 ∧ 0 < i) from fun hw => hw.1 hy),add_zero]
    exact h₀
  · rw [show 3*(y/3)+1=y by omega,show 12*(y/3)+5=4*y+1 by omega,
      show 4*(y/3)+1=Growth.first y by unfold Growth.first;split <;> omega] at h₁
    rw [Growth.rSide,Growth.side,ite_eq_left hy,ite_eq_left hy]
    by_cases hz : i=0
    · rw [ite_eq_right (show ¬ (y%3≠0 ∧ 0 < i) from fun h => (not_lt_of_ge hz.le) h.2)]
      rw [ite_eq_left hz] at h₁
      exact h₁
    · rw [ite_eq_left (show y%3≠0 ∧ 0 < i from ⟨by omega,by omega⟩)]
      rw [ite_eq_right hz] at h₁
      exact h₁
  · rw [show 3*(y/3)+2=y by omega,show 12*(y/3)+9=4*y+1 by omega,
      show 2*(y/3)+1=Growth.first y by unfold Growth.first;split <;> omega] at h₂
    have hne : y%3≠1 := by omega
    rw [Growth.rSide,Growth.side,ite_eq_right hne,ite_eq_right hne]
    by_cases hz : i=0
    · rw [ite_eq_right (show ¬ (y%3≠0 ∧ 0 < i) from fun h => (not_lt_of_ge hz.le) h.2)]
      rw [ite_eq_left hz] at h₂
      exact h₂
    · rw [ite_eq_left (show y%3≠0 ∧ 0 < i from ⟨by omega,by omega⟩)]
      rw [ite_eq_right hz] at h₂
      exact h₂

theorem growth : Source.Contact.Ridge.Routed := by
  obtain ⟨w,h⟩ := available
  exact Growth.routes h

theorem crossings (t : Table) : 0.000342 ≤ ∑ y ∈ sources, ticket y :=
  production t DurCheck.rows.profile growth

theorem transfer (t : Source.Contact.Secondary.Table) : Table := by
  obtain ⟨k,p,h,m⟩ := t
  exact ⟨k,p,⟨h.plain,h.rate,h.discount,h.level,h.periods⟩,m⟩

#print axioms available
#print axioms crossings
#print axioms transfer
end CollatzLocal.Narrow.DensityRoute.Port.RidgeCount
end
