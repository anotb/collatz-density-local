module
public import D37DeltaNovMasksHeader
public import D37FleetBook
public import Level.Five.GateNarrowReceiverCheckSound

/-! Mask closures at ranks 13, 26, 39 and 52. The longer headers use
the same three checked Fleet tables. All prices concern the exact
numerator before reduction in either modulus. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.NovMasks
open CollatzPosDens.Level.FixedTime _root_.CollatzLocal.Fold

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

section Headers
open _root_.CollatzLocal.Fold.Header
open _root_.CollatzLocal.Fold.Header.Receiver

private theorem stage10 : Full 441 10 26 :=
  combine (R:=4) (k:=10) (by decide) Compact.full185 (Covered.writes Fleet.write10)

private theorem stage17 : Full 896 17 39 :=
  combine (R:=10) (k:=16) (by decide) stage10 (Covered.writes Fleet.write16)

theorem full445 : Full 445 11 27 := raiseOne (by decide) stage10
theorem full900 : Full 900 18 40 := raiseOne (by decide) stage17

theorem full1627 : Full 1627 25 53 :=
  combine (R:=17) (k:=22) (by decide) stage17 (Covered.writes Fleet.write22)

end Headers

private theorem eight {D n : ℕ} (hD : clearance 8 + n ≤ D) :
    Opening.Closes 13 D n 8 (clearance 8) := by
  intro z hz w hw hj
  have hwidth : Header.capWidth (13-8) + w.length ≤ D := by
    rw [hw]
    exact (Nat.add_le_add_right (by decide : Header.capWidth (13-8) ≤ clearance 8) _).trans hD
  obtain ⟨t,hl,ho,ht,hm,hb⟩ := Header.align (v:=8) (f:=clearance 8)
    (by decide) hj (by decide) hz hwidth 1
  rw [mul_one] at ht
  rw [hw] at hm hb
  exact ⟨t,hl,ho,ht,hm,(Nat.le_add_right ..).trans_lt hb⟩

theorem masks {v D n : ℕ} (hv : supported v) (hD : clearance v+n ≤ D) :
    Opening.Closes (13*rank v) D n v (clearance v) := by
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Tally29.masks (v:=7) (Or.inl rfl) hD
  · exact eight hD
  · exact Tally29.masks (v:=9) (Or.inr (Or.inl rfl)) hD
  · exact Tally29.masks (v:=10) (Or.inr (Or.inr rfl)) hD
  · exact close (s:=11) (v:=15) (r:=26) (L:=445) (f:=466)
      (by decide) rfl full445 (by decide) (by decide +kernel) hD
  · exact close (s:=18) (v:=21) (r:=39) (L:=900) (f:=931)
      (by decide) rfl full900 (by decide) (by decide +kernel) hD
  · exact close (s:=25) (v:=27) (r:=52) (L:=1627) (f:=1668)
      (by decide) rfl full1627 (by decide) (by decide +kernel) hD

#print axioms full445
#print axioms full900
#print axioms full1627
#print axioms reserve
#print axioms masks

end CollatzLocal.Narrow.DensityRoute.Port.NovMasks
end
