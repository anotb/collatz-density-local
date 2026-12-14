module

public import Level.Count.Anchor.TestGXPartB
public import Level.Count.Anchor.TestGXPartD
public import Level.Count.Anchor.TestGXPartF
public import Level.Count.Anchor.TestGXPartI
public import Level.Count.Anchor.TestGXPartK
public import Level.Count.Anchor.TestGXPartN
public import Level.Count.Anchor.TestGXPartP
public import Level.Count.Anchor.TestGXPartS
public import Level.Count.Anchor.TestGXPartU

/-! # The unmarked estimate at binary skip 205 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

theorem spot205 : Bridge.FullAnchor 205 823 := by
  exact sectors (Sector.halves (i := 0) (l := 5) (Sector.halves (i := 0) (l := 6) (Sector.halves (i := 0) (l := 7) at205p0l8 at205p1l8) at205p1l7) (Sector.halves (i := 1) (l := 6) at205p2l7 at205p3l7))
    (Sector.halves (i := 1) (l := 5) at205p2l6 at205p3l6)
    (Sector.halves (i := 2) (l := 5) at205p4l6 at205p5l6)

end CollatzLocal.Narrow.TwinClaim
end
