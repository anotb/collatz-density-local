module
public import FanTideRankPowerData

/-! All grouped rows for the 329/320 moment, checked against all three lifts. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Tide.RankCert
set_option maxHeartbeats 120000000
set_option maxRecDepth 18000
set_option Elab.async false
set_option exponentiation.threshold 150000

private theorem power0 : Plane.Valid .d14 proposedPower power 1000000000 1159748718 0 729 :=
  Plane.part 0 729 (by decide +kernel)

private theorem power1 : Plane.Valid .d14 proposedPower power 1000000000 1159748718 729 1458 :=
  Plane.part 729 729 (by decide +kernel)

private theorem power2 : Plane.Valid .d14 proposedPower power 1000000000 1159748718 1458 2187 :=
  Plane.part 1458 729 (by decide +kernel)

private theorem power3 : Plane.Valid .d14 proposedPower power 1000000000 1159748718 2187 2916 :=
  Plane.part 2187 729 (by decide +kernel)

private theorem power4 : Plane.Valid .d14 proposedPower power 1000000000 1159748718 2916 3645 :=
  Plane.part 2916 729 (by decide +kernel)

private theorem power5 : Plane.Valid .d14 proposedPower power 1000000000 1159748718 3645 4374 :=
  Plane.part 3645 729 (by decide +kernel)

private theorem power6 : Plane.Valid .d14 proposedPower power 1000000000 1159748718 4374 5103 :=
  Plane.part 4374 729 (by decide +kernel)

private theorem power7 : Plane.Valid .d14 proposedPower power 1000000000 1159748718 5103 5832 :=
  Plane.part 5103 729 (by decide +kernel)

private theorem power8 : Plane.Valid .d14 proposedPower power 1000000000 1159748718 5832 6561 :=
  Plane.part 5832 729 (by decide +kernel)

theorem checkPower : Plane.check .d14 proposedPower power 1000000000 1159748718 = true :=
  ((((((((power0.join power1).join power2).join power3).join power4).join power5).join
    power6).join power7).join power8).checked (by decide) (by decide)

theorem fitPower : Fits (Plane.value .d14 proposedPower) power 1159748718 :=
  fun x hx => Plane.certified checkPower x hx

#print axioms fitPower
end CollatzLocal.TritCube.Path.Fan.Tide.RankCert
end
