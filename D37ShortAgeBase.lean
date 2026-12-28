module
public import D37SourceLow
public import D37ShortAgeCheck

/-! Charge the odd departures only until the first visit below 1024.
Even starting values cost no odd departures on their first step. -/
@[expose] public section
namespace CollatzLocal.ShortAge
open CollatzPosDens CollatzPosDens.Level.FixedTime
open Narrow.DensityRoute.Port.Source.LowProof
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

private theorem peel {y m n : ℕ} (hy : 0 < y) (hr : Reaches (tmap y) m)
    (hb : m + y%2 ≤ n) : Reaches y n := by
  obtain ⟨r,hr,he⟩ := hr
  refine ⟨r + J y 1,?_,?_⟩
  · have hh : J y 1 = y%2 := by simp [J]
    omega
  rw [Function.iterate_add_apply,clock hy,Function.iterate_one,he]

private theorem sound {y n : ℕ} (hy : 0 < y) (h : count n y ≤ 59) :
    Reaches y (200 + count n y) := by
  induction n generalizing y with
  | zero =>
    by_cases hl : y < 1024
    · rw [count,ite_eq_left hl,Nat.add_zero]
      exact tiny hy hl
    simp [count,hl] at h
  | succ n ih =>
    by_cases hl : y < 1024
    · rw [count,ite_eq_left hl,Nat.add_zero]
      exact tiny hy hl
    rw [count,ite_eq_right hl,show hop y = tmap y by rfl] at h ⊢
    exact peel hy (ih (t_pos hy) (by omega)) (by omega)

theorem small {y : ℕ} (hy : 0 < y) (hu : y < 2^13) : Reaches y 259 := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    rcases Nat.mod_two_eq_zero_or_one y with he|ho
    · have hlt : tmap y < y := by rw [tmap,ite_eq_left he]; omega
      exact peel hy (ih _ hlt (t_pos hy) (hlt.trans hu)) (by omega)
    obtain ⟨k,rfl⟩ := Nat.odd_iff.mpr ho
    have hb := base k (by omega)
    obtain ⟨r,hr,h₁⟩ := sound hy hb
    exact ⟨r,by omega,h₁⟩

#print axioms small
end CollatzLocal.ShortAge
end
