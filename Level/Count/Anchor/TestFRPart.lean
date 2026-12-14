module

public import Level.Count.Anchor.TestFRPartA
public import Level.Count.Anchor.TestFRPartB
public import Level.Count.Anchor.TestFRPartE
public import Level.Count.Anchor.TestFRPartJ
public import Level.Count.Anchor.TestFRPartM
public import Level.Count.Anchor.TestFRPartO
public import Level.Count.Anchor.TestFRPartR
public import Level.Count.Anchor.TestFRPartT
public import Level.Count.Anchor.TestFRPartY
public import Level.Count.Anchor.TestFRPartAC
public import Level.Count.Anchor.TestFRPartAE
public import Level.Count.Anchor.TestFRPartAG

/-! # The unmarked estimate at binary skip 173 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

theorem spot173 : Bridge.FullAnchor 173 802 := by
  exact sectors (Sector.halves (i := 0) (l := 5) (Sector.halves (i := 0) (l := 6) (Sector.halves (i := 0) (l := 7) (Sector.halves (i := 0) (l := 8) (Sector.halves (i := 0) (l := 9) at173p0l10 at173p1l10) at173p1l9) at173p1l8) (Sector.halves (i := 1) (l := 7) at173p2l8 at173p3l8)) (Sector.halves (i := 1) (l := 6) at173p2l7 at173p3l7))
    (Sector.halves (i := 1) (l := 5) at173p2l6 at173p3l6)
    (Sector.halves (i := 2) (l := 5) at173p4l6 at173p5l6)

end CollatzLocal.Narrow.TwinClaim
end
