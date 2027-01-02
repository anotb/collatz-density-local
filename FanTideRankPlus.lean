module
public import FanTideRankPlusData

/-! All grouped rows for the 251/250 moment, checked against all three lifts. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Tide.RankCert
set_option maxHeartbeats 120000000
set_option maxRecDepth 18000
set_option Elab.async false
set_option exponentiation.threshold 150000

private theorem plus0 : Plane.Valid .d14 proposedPlus plus 1000000000 1020143057 0 729 :=
  Plane.part 0 729 (by decide +kernel)

private theorem plus1 : Plane.Valid .d14 proposedPlus plus 1000000000 1020143057 729 1458 :=
  Plane.part 729 729 (by decide +kernel)

private theorem plus2 : Plane.Valid .d14 proposedPlus plus 1000000000 1020143057 1458 2187 :=
  Plane.part 1458 729 (by decide +kernel)

private theorem plus3 : Plane.Valid .d14 proposedPlus plus 1000000000 1020143057 2187 2916 :=
  Plane.part 2187 729 (by decide +kernel)

private theorem plus4 : Plane.Valid .d14 proposedPlus plus 1000000000 1020143057 2916 3645 :=
  Plane.part 2916 729 (by decide +kernel)

private theorem plus5 : Plane.Valid .d14 proposedPlus plus 1000000000 1020143057 3645 4374 :=
  Plane.part 3645 729 (by decide +kernel)

private theorem plus6 : Plane.Valid .d14 proposedPlus plus 1000000000 1020143057 4374 5103 :=
  Plane.part 4374 729 (by decide +kernel)

private theorem plus7 : Plane.Valid .d14 proposedPlus plus 1000000000 1020143057 5103 5832 :=
  Plane.part 5103 729 (by decide +kernel)

private theorem plus8 : Plane.Valid .d14 proposedPlus plus 1000000000 1020143057 5832 6561 :=
  Plane.part 5832 729 (by decide +kernel)

theorem checkPlus : Plane.check .d14 proposedPlus plus 1000000000 1020143057 = true :=
  ((((((((plus0.join plus1).join plus2).join plus3).join plus4).join plus5).join
    plus6).join plus7).join plus8).checked (by decide) (by decide)

theorem fitPlus : Fits (Plane.value .d14 proposedPlus) plus 1020143057 :=
  fun x hx => Plane.certified checkPlus x hx

#print axioms fitPlus
end CollatzLocal.TritCube.Path.Fan.Tide.RankCert
end
