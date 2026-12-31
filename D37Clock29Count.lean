module

public import D37FoothillCount
public import D37Clock29Visit

/-! The two-threshold clock enables the shorter suffix at the same
470000 cutoff. The visit fee stays at 120. -/

public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Calendar.Sooner
open Raised (Pass Costs entry)
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime

set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option exponentiation.threshold 500000

theorem visits29 {u p : ℕ} (hp : p ≤ 27957) (hc : Raised.Costs u) :
    TerminalVisits (Raised.Pass u) (63441+p) (63832+p) 15499 := by
  intro N t h hl hu hn
  have ht : 1 ≤ t := Nat.le_trans (Nat.two_pow_pos _) hl
  have hgap : 2^376958 * t ≤ N := by
    have h₀ := Nat.mul_le_mul_left (2^376958) hu.le
    rw [← pow_add] at h₀
    exact h₀.trans ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (by omega : 376958+(63832+p) ≤ 470000)).trans hn)
  obtain ⟨A,ξ,hA,_,hξ,hs⟩ := Raised.entry hc ht h
  rcases lt_or_ge N (2^150000000*t) with hmid|hlate
  · apply Clock.Shorter.visit Mixed.primitive hA hξ ht hgap hmid
    intro β hβ hb ho
    exact (Mixed.restart67 ⟨_,hA⟩ hβ hb ht (hs β hβ ho)).1
  · have ha := Restart.one_weighted A
    obtain ⟨lo,hi⟩ := Mixed.restart67 ⟨ξ,hA⟩ ha
      (Restart.inherited_decreasing (Restart.one_inherited A)) ht (hs _ ha (fun _ _ => rfl))
    exact Fourth.Wide.weaken (Restart.late_visit67 Mixed.primitive hA hξ ht lo hi hlate)
      (by decide)

#print axioms visits29

end CollatzLocal.Narrow.DensityRoute.Port.Calendar.Sooner

namespace CollatzLocal.Narrow.DensityRoute.Port.Clock29
open Finset _root_.CollatzLocal.Five CollatzPosDens.Level.FixedTime Gap
open Source.Contact.Ridge
open RidgeCount (Band kept small supply crossings last)
set_option maxHeartbeats 7600000
set_option maxRecDepth 22000
set_option exponentiation.threshold 600000

theorem prices {p : ℕ} (hl : 11181 ≤ p) (hh : p ≤ 27957) :
    Prices 771 14233 135040 19797 (16916+p) 7412 (63441+p) (63832+p)
      15499 120 470000 (3^8972) 14 19 (37618+p+19) := by
  constructor
  · exact DensityCarry.prices.odd
  · exact DensityCarry.prices.small
  · decide
  all_goals omega

theorem visits {p : ℕ} (hp : p ≤ 27957) :
    Calendar.Sooner.TerminalVisits (Calendar.Raised.Pass 0) (63441+p) (63832+p) 15499 :=
  Calendar.Sooner.visits29 hp
    (Calendar.Reweight40.closed _root_.CollatzLocal.VectorRoot.Sweep.Panel.reweighted
      (by decide) (by decide))


theorem count {p N : ℕ} (t : Table)
    (comp : ∀ E, Stage.Comparisons (Stage.Target E))

    (introductory : ∃ E : Finset ℕ, E ⊆ range (3^2091) ∧ Stage.fraction 2091 E ≤ RelayCount.beginCap ∧
        Long.Suffixes p E (Calendar.Raised.Pass 0))
    (hl : 11181 ≤ p) (hh : p ≤ 27957) (hn : 4 ≤ N) :
    N ≤ 2^(37618+p) * (clockBand N).card := by
  rcases le_total N (2^470000) with hN|hN
  · refine (_root_.CollatzLocal.Narrow.Renew.higher hn hN).trans ?_
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨E,_,hi,hs⟩ := introductory
  obtain ⟨B,hm,ha,hg⟩ := supply small (crossings t) hi (comp E)
  obtain ⟨v,h⟩ := Foothill.pack (S:=kept B) (last small) hm ha hg hs (visits hh)
  exact last_after_cut (P:=37618+p) (G:=19) v (prices hl hh) (by omega) h hN


#print axioms prices
#print axioms visits
#print axioms count
end CollatzLocal.Narrow.DensityRoute.Port.Clock29
end