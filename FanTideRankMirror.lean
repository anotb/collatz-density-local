module
public import FanTideRankMirrorData

/-! All grouped rows for the 320/329 moment, checked against all three lifts. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Tide.RankCert
set_option maxHeartbeats 120000000
set_option maxRecDepth 18000
set_option Elab.async false
set_option exponentiation.threshold 150000

private theorem mirror0 : Plane.Valid .d14 proposedMirror mirror 1000000000 1115676105 0 729 :=
  Plane.part 0 729 (by decide +kernel)

private theorem mirror1 : Plane.Valid .d14 proposedMirror mirror 1000000000 1115676105 729 1458 :=
  Plane.part 729 729 (by decide +kernel)

private theorem mirror2 : Plane.Valid .d14 proposedMirror mirror 1000000000 1115676105 1458 2187 :=
  Plane.part 1458 729 (by decide +kernel)

private theorem mirror3 : Plane.Valid .d14 proposedMirror mirror 1000000000 1115676105 2187 2916 :=
  Plane.part 2187 729 (by decide +kernel)

private theorem mirror4 : Plane.Valid .d14 proposedMirror mirror 1000000000 1115676105 2916 3645 :=
  Plane.part 2916 729 (by decide +kernel)

private theorem mirror5 : Plane.Valid .d14 proposedMirror mirror 1000000000 1115676105 3645 4374 :=
  Plane.part 3645 729 (by decide +kernel)

private theorem mirror6 : Plane.Valid .d14 proposedMirror mirror 1000000000 1115676105 4374 5103 :=
  Plane.part 4374 729 (by decide +kernel)

private theorem mirror7 : Plane.Valid .d14 proposedMirror mirror 1000000000 1115676105 5103 5832 :=
  Plane.part 5103 729 (by decide +kernel)

private theorem mirror8 : Plane.Valid .d14 proposedMirror mirror 1000000000 1115676105 5832 6561 :=
  Plane.part 5832 729 (by decide +kernel)

theorem checkMirror : Plane.check .d14 proposedMirror mirror 1000000000 1115676105 = true :=
  ((((((((mirror0.join mirror1).join mirror2).join mirror3).join mirror4).join mirror5).join
    mirror6).join mirror7).join mirror8).checked (by decide) (by decide)

theorem fitMirror : Fits (Plane.value .d14 proposedMirror) mirror 1115676105 :=
  fun x hx => Plane.certified checkMirror x hx

#print axioms fitMirror
end CollatzLocal.TritCube.Path.Fan.Tide.RankCert
end
