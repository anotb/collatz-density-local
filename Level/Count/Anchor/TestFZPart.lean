module

public import Level.Count.Anchor.TestFZPartC
public import Level.Count.Anchor.TestFZPartF
public import Level.Count.Anchor.TestFZPartI
public import Level.Count.Anchor.TestFZPartL
public import Level.Count.Anchor.TestFZPartN
public import Level.Count.Anchor.TestFZPartP
public import Level.Count.Anchor.TestFZPartR
public import Level.Count.Anchor.TestFZPartT
public import Level.Count.Anchor.TestFZPartV
public import Level.Count.Anchor.TestFZPartW

/-! # The unmarked estimate at binary skip 181 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

theorem spot181 : Bridge.FullAnchor 181 823 := by
  exact sectors (Sector.halves (i := 0) (l := 5) (Sector.halves (i := 0) (l := 6) (Sector.halves (i := 0) (l := 7) (Sector.halves (i := 0) (l := 8) at181p0l9 at181p1l9) at181p1l8) at181p1l7) (Sector.halves (i := 1) (l := 6) at181p2l7 at181p3l7))
    (Sector.halves (i := 1) (l := 5) at181p2l6 at181p3l6)
    (Sector.halves (i := 2) (l := 5) at181p4l6 at181p5l6)

end CollatzLocal.Narrow.TwinClaim
end
