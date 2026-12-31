module

public import D37WsevenRaise
public import D37Final
public import D37ForwardVisit
public import D37Mixed
public import D37RestartLate

/-! Terminal visits above the raised calendar threshold. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Calendar.Sooner
open Raised (Pass Costs entry)
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime

set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option exponentiation.threshold 500000

def TerminalVisits (good : ℕ → Prop) (low high expense : ℕ) : Prop :=
  ∀ {N t : ℕ}, good (t % 3^1560) → 2^low ≤ t → t < 2^high →
    2^470000 ≤ N → Fourth.Visit expense 120 N t

theorem visits {u p : ℕ} (hp : p ≤ 27957) (hc : Raised.Costs u) :
    TerminalVisits (Raised.Pass u) (63441+p) (63832+p) 15999 := by
  intro N t h hl hu hn
  have ht : 1 ≤ t := Nat.le_trans (Nat.two_pow_pos _) hl
  have hgap : 2^376458 * t ≤ N := by
    have h₀ := Nat.mul_le_mul_left (2^376458) hu.le
    rw [← pow_add] at h₀
    exact h₀.trans ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (by omega : 376458+(63832+p) ≤ 470000)).trans hn)
  obtain ⟨A,ξ,hA,_,hξ,hs⟩ := Raised.entry hc ht h
  rcases lt_or_ge N (2^150000000*t) with hmid|hlate
  · apply Clock.Forward.visit Mixed.primitive hA hξ ht hgap hmid
    intro β hβ hb ho
    exact (Mixed.restart67 ⟨_,hA⟩ hβ hb ht (hs β hβ ho)).1
  · have ha := Restart.one_weighted A
    obtain ⟨lo,hi⟩ := Mixed.restart67 ⟨ξ,hA⟩ ha
      (Restart.inherited_decreasing (Restart.one_inherited A)) ht (hs _ ha (fun _ _ => rfl))
    exact Fourth.Wide.weaken (Restart.late_visit67 Mixed.primitive hA hξ ht lo hi hlate)
      (by decide)

#print axioms visits

end CollatzLocal.Narrow.DensityRoute.Port.Calendar.Sooner
end
