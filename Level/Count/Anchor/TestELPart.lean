module

public import Level.Count.Anchor.TestELPartA
public import Level.Count.Anchor.TestELPartB
public import Level.Count.Anchor.TestELPartC
public import Level.Count.Anchor.TestELPartE
public import Level.Count.Anchor.TestELPartG
public import Level.Count.Anchor.TestELPartI
public import Level.Count.Anchor.TestELPartK
public import Level.Count.Anchor.TestELPartM
public import Level.Count.Anchor.TestELPartP
public import Level.Count.Anchor.TestELPartR
public import Level.Count.Anchor.TestELPartT
public import Level.Count.Anchor.TestELPartU
public import Level.Count.Anchor.TestELPartV
public import Level.Count.Anchor.TestELPartW
public import Level.Count.Anchor.TestELPartX

/-! # The unmarked estimate at binary skip 141 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

theorem spot141 : Bridge.FullAnchor 141 802 := by
  exact sectors (Sector.halves (i := 0) (l := 5) (Sector.halves (i := 0) (l := 6) (Sector.halves (i := 0) (l := 7) (Sector.halves (i := 0) (l := 8) (Sector.halves (i := 0) (l := 9) (Sector.halves (i := 0) (l := 10) at141p0l11 at141p1l11) at141p1l10) at141p1l9) (Sector.halves (i := 1) (l := 8) at141p2l9 at141p3l9)) (Sector.halves (i := 1) (l := 7) at141p2l8 at141p3l8)) (Sector.halves (i := 1) (l := 6) at141p2l7 at141p3l7))
    (Sector.halves (i := 1) (l := 5) (Sector.halves (i := 2) (l := 6) at141p4l7 at141p5l7) at141p3l6)
    (Sector.halves (i := 2) (l := 5) at141p4l6 at141p5l6)

end CollatzLocal.Narrow.TwinClaim
end
