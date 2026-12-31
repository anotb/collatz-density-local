module
public import D37RidgeScore
public import D37FoothillVisit
public import D37PoolClear
public import D37ReweightVisit40
public import D37ReweightPanel

/-! The loss at a medium cutoff is passed to a new count with a later
boundary. The entrance condition retains the exact length and both clocks. -/
public section
namespace CollatzLocal.Narrow.Renew
open Five
set_option maxHeartbeats 4200000
set_option maxRecDepth 21000
set_option exponentiation.threshold 600000

theorem higher {N : ℕ} (h : 4 ≤ N) (hi : N ≤ 2^470000) :
    N ≤ 2^47022 * (clockBand N).card := by
  rcases lt_or_ge N (2^18) with hn | hn
  · refine hn.le.trans ?_
    exact (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by decide : 18 ≤ 47022)).trans
      (Nat.le_mul_of_pos_right _ (RidgeBase.nonempty h))
  exact interpolate (k:=1) (by decide) (_root_.CollatzLocal.Narrow.RangePlus.verified.power N hn) hi (by decide)


#print axioms higher
end CollatzLocal.Narrow.Renew

namespace CollatzLocal.Narrow.DensityRoute.Port.Foothill
open Finset _root_.CollatzLocal.Five CollatzPosDens.Level.FixedTime Gap
open Source.Contact.Ridge
open RidgeCount (Band kept small supply crossings last)
set_option maxHeartbeats 7600000
set_option maxRecDepth 22000
set_option exponentiation.threshold 600000

variable {E S : Finset ℕ} {good : ℕ → Prop} {p expense : ℕ}

theorem pack (hs : LastHigh S 14233)
    (hm : 1 ≤ (2:ℚ)^771*mass S)
    (ha : ∀ x ∈ S, Band x)
    (hg : ∀ x ∈ S, Stage.Reach (Stage.Target E) x 19797 6881 20410 292 55)
    (hc : Long.Suffixes p E good) (hv : Calendar.Sooner.TerminalVisits good (63441+p) (63832+p) expense) :
    ∃ d : Inputs 771 14233 135040 19797 (16916+p) 7412 (63441+p)
      (63832+p) (17757+p) expense 120 470000 (3^8972), LastHigh d.S 14233 := by
  obtain ⟨W,q,h⟩ := RidgeCount.assemble hc ha hg
  have hn : clean S ∅ (3^8972) = S := by simp [clean]
  have visit : ∀ M, 2^470000 ≤ M → ∀ u ∈ S.sigma W,
      Fourth.Visit expense 120 M (recv q u) := by
    intro M hM u hu
    exact hv (h.passes u hu) (h.offers.height u hu).1 (h.offers.height u hu).2 hM
  let data : Inputs 771 14233 135040 19797 (16916+p) 7412 (63441+p)
      (63832+p) (17757+p) expense 120 470000 (3^8972) :=
    { S := S, B := ∅, W := W, q := q
      window := fun x hx => ⟨(ha x hx).1,(ha x hx).2.1,(ha x hx).2.2.1⟩
      narrow := by simp
      large := hm
      rows := by rw [hn]; exact h.offers
      visits := by rw [hn]; exact visit }
  exact ⟨data,hs⟩

theorem prices {p : ℕ} (hl : 11681 ≤ p) (hh : p ≤ 27957) :
    Prices 771 14233 135040 19797 (16916+p) 7412 (63441+p) (63832+p)
      15999 120 470000 (3^8972) 14 19 (37618+p+19) := by
  constructor
  · exact DensityCarry.prices.odd
  · exact DensityCarry.prices.small
  · decide
  all_goals omega

theorem visits {p : ℕ} (hp : p ≤ 27957) :
    Calendar.Sooner.TerminalVisits (Calendar.Raised.Pass 0) (63441+p) (63832+p) 15999 :=
  Calendar.Sooner.visits hp
    (Calendar.Reweight40.closed _root_.CollatzLocal.VectorRoot.Sweep.Panel.reweighted
      (by decide) (by decide))


theorem count {p N : ℕ} (t : Table)
    (comp : ∀ E, Stage.Comparisons (Stage.Target E))

    (introductory : ∃ E : Finset ℕ, E ⊆ range (3^2091) ∧ Stage.fraction 2091 E ≤ RelayCount.beginCap ∧
        Long.Suffixes p E (Calendar.Raised.Pass 0))
    (hl : 11681 ≤ p) (hh : p ≤ 27957) (hn : 4 ≤ N) :
    N ≤ 2^(37618+p) * (clockBand N).card := by
  rcases le_total N (2^470000) with hN|hN
  · refine (_root_.CollatzLocal.Narrow.Renew.higher hn hN).trans ?_
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨E,_,hi,hs⟩ := introductory
  obtain ⟨B,hm,ha,hg⟩ := supply small (crossings t) hi (comp E)
  obtain ⟨v,h⟩ := pack (S:=kept B) (last small) hm ha hg hs (visits hh)
  exact last_after_cut (P:=37618+p) (G:=19) v (prices hl hh) (by omega) h hN


#print axioms pack
#print axioms prices
#print axioms visits
#print axioms count
end CollatzLocal.Narrow.DensityRoute.Port.Foothill
end
