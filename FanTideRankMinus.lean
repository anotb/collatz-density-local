module
public import FanTideRankMinusData

/-! All grouped rows for the 250/251 moment, checked against all three lifts. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Tide.RankCert
set_option maxHeartbeats 120000000
set_option maxRecDepth 18000
set_option Elab.async false
set_option exponentiation.threshold 150000

private theorem minus0 : Plane.Valid .d14 proposedMinus minus 1000000000 1016365338 0 729 :=
  Plane.part 0 729 (by decide +kernel)

private theorem minus1 : Plane.Valid .d14 proposedMinus minus 1000000000 1016365338 729 1458 :=
  Plane.part 729 729 (by decide +kernel)

private theorem minus2 : Plane.Valid .d14 proposedMinus minus 1000000000 1016365338 1458 2187 :=
  Plane.part 1458 729 (by decide +kernel)

private theorem minus3 : Plane.Valid .d14 proposedMinus minus 1000000000 1016365338 2187 2916 :=
  Plane.part 2187 729 (by decide +kernel)

private theorem minus4 : Plane.Valid .d14 proposedMinus minus 1000000000 1016365338 2916 3645 :=
  Plane.part 2916 729 (by decide +kernel)

private theorem minus5 : Plane.Valid .d14 proposedMinus minus 1000000000 1016365338 3645 4374 :=
  Plane.part 3645 729 (by decide +kernel)

private theorem minus6 : Plane.Valid .d14 proposedMinus minus 1000000000 1016365338 4374 5103 :=
  Plane.part 4374 729 (by decide +kernel)

private theorem minus7 : Plane.Valid .d14 proposedMinus minus 1000000000 1016365338 5103 5832 :=
  Plane.part 5103 729 (by decide +kernel)

private theorem minus8 : Plane.Valid .d14 proposedMinus minus 1000000000 1016365338 5832 6561 :=
  Plane.part 5832 729 (by decide +kernel)

theorem checkMinus : Plane.check .d14 proposedMinus minus 1000000000 1016365338 = true :=
  ((((((((minus0.join minus1).join minus2).join minus3).join minus4).join minus5).join
    minus6).join minus7).join minus8).checked (by decide) (by decide)

theorem fitMinus : Fits (Plane.value .d14 proposedMinus) minus 1016365338 :=
  fun x hx => Plane.certified checkMinus x hx

#print axioms fitMinus
end CollatzLocal.TritCube.Path.Fan.Tide.RankCert
end
