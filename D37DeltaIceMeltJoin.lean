module
public import D37DeltaIceFrostWindow
public import D37DeltaIceMeltTransfer
public import D37DeltaIceHeaderResult66
public import D37DeltaIceOne
public import D37DeltaIceAir
public import D37SlimProfiles
public import D37GrantSealed

public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Ice
open Finset _root_.CollatzLocal.Five
open WeightLink (Age Visits)
open Gap
set_option maxHeartbeats 8800000
set_option maxRecDepth 26000
set_option exponentiation.threshold 700000

theorem frostVisits (p : ℕ) : Visits p 14399 120 (300000+(63832+p)) := by
  intro N t h hl hu hn
  have ht : 1 ≤ t := Nat.le_trans (Nat.two_pow_pos _) hl
  apply Clock.Air.window Mixed.primitive (Calendar.Reweight40.paid _root_.CollatzLocal.VectorRoot.Sweep.Panel.reweighted) ht h
  rw [pow_add] at hn
  exact (Nat.mul_le_mul_left _ hu.le).trans hn

theorem settle {p P N fee : ℕ} (paid : MeltTransfer.Price fee)
    (opening : ∃ E : Finset ℕ, E ⊆ range (3^2091) ∧ Stage.fraction 2091 E ≤ MeltCredit.beginPrice ∧
        Long.Suffixes p E (Calendar.Raised.Pass 0))
    (room : 100000000 * 14399 + 41503751 * (112394+7412) ≤ 100000000*(63441+p)+50000000)
    (early : 12*(300000+(63832+p))+1143 ≤ 127*P)
    (balance : 120+0+(771+fee+(16916+p)) ≤ P)
    (hN : 4 ≤ N) : N ≤ 2^P * CollatzInterval.D N := by
  rcases le_total N (2^(300000+(63832+p))) with h|h
  · exact bridge (by omega) hN early h
  rw [CollatzInterval.agrees]
  exact MeltTransfer.after paid _root_.CollatzLocal.Frugal.Gain.Books.Account.supply opening
    (by decide : 112394 ≤ 135040) (fun hx => RiverCount.age hx)
    (frostVisits p) (by omega) room balance h

#print axioms settle
end CollatzLocal.Narrow.DensityRoute.Port.Ice
end
