module

public import Level.Count.Anchor.TestFJPartB
public import Level.Count.Anchor.TestFJPartC
public import Level.Count.Anchor.TestFJPartF
public import Level.Count.Anchor.TestFJPartK
public import Level.Count.Anchor.TestFJPartP
public import Level.Count.Anchor.TestFJPartT
public import Level.Count.Anchor.TestFJPartY
public import Level.Count.Anchor.TestFJPartAB
public import Level.Count.Anchor.TestFJPartAD
public import Level.Count.Anchor.TestFJPartAF
public import Level.Count.Anchor.TestFJPartAH
public import Level.Count.Anchor.TestFJPartAJ
public import Level.Count.Anchor.TestFJPartAL

/-! # The unmarked estimate at binary skip 165 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

theorem spot165 : Bridge.FullAnchor 165 802 := by
  exact sectors (Sector.halves (i := 0) (l := 5) (Sector.halves (i := 0) (l := 6) (Sector.halves (i := 0) (l := 7) (Sector.halves (i := 0) (l := 8) (Sector.halves (i := 0) (l := 9) at165p0l10 at165p1l10) at165p1l9) at165p1l8) (Sector.halves (i := 1) (l := 7) at165p2l8 at165p3l8)) (Sector.halves (i := 1) (l := 6) at165p2l7 at165p3l7))
    (Sector.halves (i := 1) (l := 5) (Sector.halves (i := 2) (l := 6) at165p4l7 at165p5l7) at165p3l6)
    (Sector.halves (i := 2) (l := 5) at165p4l6 at165p5l6)

end CollatzLocal.Narrow.TwinClaim
end
