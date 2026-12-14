module

public import Level.Count.Anchor.TestHFPartA
public import Level.Count.Anchor.TestHFPartB
public import Level.Count.Anchor.TestHFPartC
public import Level.Count.Anchor.TestHFPartF
public import Level.Count.Anchor.TestHFPartG
public import Level.Count.Anchor.TestHFPartI
public import Level.Count.Anchor.TestHFPartJ
public import Level.Count.Anchor.TestHFPartK

/-! # The unmarked estimate at binary skip 213 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

theorem spot213 : Bridge.FullAnchor 213 823 := by
  exact sectors (Sector.halves (i := 0) (l := 5) (Sector.halves (i := 0) (l := 6) (Sector.halves (i := 0) (l := 7) at213p0l8 at213p1l8) at213p1l7) at213p1l6)
    (Sector.halves (i := 1) (l := 5) at213p2l6 at213p3l6)
    (Sector.halves (i := 2) (l := 5) at213p4l6 at213p5l6)

end CollatzLocal.Narrow.TwinClaim
end
