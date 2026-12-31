module
public import D37DeltaCross
public import D37ReweightVisit40
public import D37ReweightPanel
public import D37GrainPeak
public import D37RidgeBase
public import D37Meaning
public import DensityCross27
import all Level.Five.GateNarrowThirdMany

/-! A single positive receiver suffices below 20,000. The clock is the
first-visit clock of its odd part. The short range has no receiver hypothesis. -/
public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Ice
open Finset _root_.CollatzLocal.Five Fourth CollatzPosDens.Level.FixedTime
set_option maxHeartbeats 6200000
set_option maxRecDepth 24000
set_option exponentiation.threshold 600000
variable {A Z N t r h b : ℕ}

theorem bridge (ha : 3 ≤ A) (h : 4 ≤ N)
    (hz : 12*Z + 1143 ≤ 127*A) (hn : N ≤ 2^Z) : N ≤ 2^A * CollatzInterval.D N := by
  rw [CollatzInterval.agrees]
  rcases lt_or_ge N 6 with hs | hs
  · refine hs.le.trans ((show 6 ≤ 2^3 by decide).trans ?_)
    exact (Nat.pow_le_pow_right (by decide) ha).trans
      (Nat.le_mul_of_pos_right _ (Renew.RidgeBase.nonempty h))
  exact Renew.interpolate (k:=12) (by decide) (RangePlus.Wide.Deep.power _ hs) hn (by omega)

theorem short (h : 4 ≤ N) (hn : N ≤ 2^211560) :
    N ≤ 2^19999 * CollatzInterval.D N := bridge (by decide) h (by decide) hn

theorem earlier (h : 4 ≤ N) (hn : N ≤ 2^176752) :
    N ≤ 2^16710 * CollatzInterval.D N := bridge (by decide) h (by decide) hn

theorem window (ht : 1 ≤ t) (pass : Calendar.Raised.Pass 0 (t%3^1560))
    (hgap : 2^143999*t ≤ N) : Fourth.Visit 15499 120 N t := by
  have hcost : Calendar.Raised.Costs 0 :=
    Calendar.Reweight40.closed _root_.CollatzLocal.VectorRoot.Sweep.Panel.reweighted
      (by decide) (by decide)
  obtain ⟨B,ξ,hB,_,hξ,hs⟩ := Calendar.Raised.entry hcost ht pass
  rcases lt_or_ge N (2^150000000*t) with hmid|hlate
  · apply Clock.Cross.visit Mixed.primitive hB hξ ht hgap hmid
    intro β hβ hb ho
    exact (Mixed.restart67 ⟨_,hB⟩ hβ hb ht (hs β hβ ho)).1
  · have ha := Restart.one_weighted B
    obtain ⟨lo,hi⟩ := Mixed.restart67 ⟨ξ,hB⟩ ha
      (Restart.inherited_decreasing (Restart.one_inherited B)) ht (hs _ ha (fun _ _ => rfl))
    exact Fourth.Wide.weaken (Restart.late_visit67 Mixed.primitive hB hξ ht lo hi hlate)
      (by decide)

theorem one (hl : 10 ≤ h) (lo : 2^h ≤ t) (hi : t ≤ 2^b)
    (cost : 100000000 * 15499 + 41503751 * r ≤ 100000000 * h + 50000000)
    (arrives : collatzAccel^[r] (oddPart t) = 1)
    (pass : Calendar.Raised.Pass 0 (t%3^1560))
    (cut : 12*(143999+b) + 1143 ≤ 127*(120+b))
    (hN : 4 ≤ N) : N ≤ 2^(120+b) * CollatzInterval.D N := by
  rcases le_total N (2^(143999+b)) with sm|large
  · exact bridge (by omega) hN cut sm
  rw [CollatzInterval.agrees]
  have gap : 2^143999*t ≤ N := (Nat.mul_le_mul_left _ hi).trans (by rwa [← pow_add])
  have ht : 1024 ≤ t :=
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hl).trans lo
  have ht' : 3*t ≤ N := (Nat.mul_le_mul_right _ (by decide : 3 ≤ 2^143999)).trans gap
  obtain ⟨U,hu,hu',_⟩ := (window (by omega) pass gap).count ht ht' arrives
    (Third.from_budget hl lo cost)
  have ht'' : 2^120 * t ≤ 2^(120+b) := by rw [pow_add]; exact Nat.mul_le_mul_left _ hi
  have hx := hu.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ht'') (card_le_card hu'))
  rw [Nat.mul_assoc] at hx
  exact Nat.le_of_mul_le_mul_left (le_trans (Nat.mul_le_mul_right N (by decide : 5 ≤ 6)) hx)
    (by decide : 0 < 5)

theorem single_target (lo : 2^19878 ≤ t) (hi : t ≤ 2^19879)
    (age : r ≤ 10552) (arrives : collatzAccel^[r] (oddPart t) = 1)
    (pass : Calendar.Raised.Pass 0 (t%3^1560)) (hN : 4 ≤ N) :
    N ≤ 2^19999 * CollatzInterval.D N :=
  one (by decide) lo hi (by omega) arrives pass (by decide) hN

#print axioms short
#print axioms earlier
#print axioms window
#print axioms single_target
end CollatzLocal.Narrow.DensityRoute.Port.Ice
end
