module

public import Level.Count.Anchor.TestFBPartB
public import Level.Count.Anchor.TestFBPartC
public import Level.Count.Anchor.TestFBPartF
public import Level.Count.Anchor.TestFBPartK
public import Level.Count.Anchor.TestFBPartO
public import Level.Count.Anchor.TestFBPartR
public import Level.Count.Anchor.TestFBPartU
public import Level.Count.Anchor.TestFBPartW
public import Level.Count.Anchor.TestFBPartY
public import Level.Count.Anchor.TestFBPartAA
public import Level.Count.Anchor.TestFBPartAC
public import Level.Count.Anchor.TestFBPartAE
public import Level.Count.Anchor.TestFBPartAF

/-! # The unmarked estimate at binary skip 157 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

theorem spot157 : Bridge.FullAnchor 157 802 := by
  exact sectors (Sector.halves (i := 0) (l := 5) (Sector.halves (i := 0) (l := 6) (Sector.halves (i := 0) (l := 7) (Sector.halves (i := 0) (l := 8) (Sector.halves (i := 0) (l := 9) at157p0l10 at157p1l10) at157p1l9) at157p1l8) (Sector.halves (i := 1) (l := 7) at157p2l8 at157p3l8)) (Sector.halves (i := 1) (l := 6) at157p2l7 at157p3l7))
    (Sector.halves (i := 1) (l := 5) (Sector.halves (i := 2) (l := 6) at157p4l7 at157p5l7) at157p3l6)
    (Sector.halves (i := 2) (l := 5) at157p4l6 at157p5l6)

end CollatzLocal.Narrow.TwinClaim
end
