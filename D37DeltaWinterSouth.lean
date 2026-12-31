module
public import D37DeltaWinterHeader
public import D37DeltaNovMasks

public import D37DeltaWinterStepBook

public import D37DeltaBloomEightSound
public import D37DeltaBloomSouthBook

/-! One more mark in the fourteen-trit block at offset sixteen
saves 145 positions there and four in the initial block. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Winter.South
open _root_.CollatzLocal.Fold.Header
open _root_.CollatzLocal.Fold.Header.Receiver

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem entrance : Full 3335 50 87 := by
  have a : Full 80 8 18 := NovMasks.raiseOne (by decide) Winter.Header.full
  have part10 : Full 264 15 31 :=
    combine (R:=8) (k:=10) (by decide) a (Covered.writes WinterStep.write10)
  have part16 : Full 574 23 45 :=
    combine (R:=15) (k:=16) (by decide) part10 (Covered.writes (Receiver.South.covered Receiver.South.verified))
  have part22 : Full 1305 31 59 :=
    combine (R:=23) (k:=22) (by decide) part16 (Covered.writes Fleet.write22)
  have part28 : Full 2245 40 73 :=
    combine (R:=31) (k:=28) (by decide) part22 (Covered.writes Fleet.write28)
  have part33 : Full 3335 50 87 :=
    combine (R:=40) (k:=33) (by decide) part28 (Covered.writes Fleet.write33)
  exact part33

theorem entrance_larger {T : ℕ} (h : 3335 ≤ T) : Full T 50 87 :=
  fun x hx => (entrance x hx).pad h

#print axioms entrance
#print axioms entrance_larger
end CollatzLocal.Narrow.DensityRoute.Port.Winter.South
end
