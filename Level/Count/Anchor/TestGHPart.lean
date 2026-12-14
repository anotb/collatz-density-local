module

public import Level.Count.Anchor.TestGHPartG
public import Level.Count.Anchor.TestGHPartL
public import Level.Count.Anchor.TestGHPartP
public import Level.Count.Anchor.TestGHPartS
public import Level.Count.Anchor.TestGHPartU
public import Level.Count.Anchor.TestGHPartW
public import Level.Count.Anchor.TestGHPartY
public import Level.Count.Anchor.TestGHPartAA
public import Level.Count.Anchor.TestGHPartAB

/-! # The unmarked estimate at binary skip 189 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

theorem spot189 : Bridge.FullAnchor 189 823 := by
  exact sectors (Sector.halves (i := 0) (l := 5) (Sector.halves (i := 0) (l := 6) (Sector.halves (i := 0) (l := 7) at189p0l8 at189p1l8) at189p1l7) (Sector.halves (i := 1) (l := 6) at189p2l7 at189p3l7))
    (Sector.halves (i := 1) (l := 5) at189p2l6 at189p3l6)
    (Sector.halves (i := 2) (l := 5) at189p4l6 at189p5l6)

end CollatzLocal.Narrow.TwinClaim
end
