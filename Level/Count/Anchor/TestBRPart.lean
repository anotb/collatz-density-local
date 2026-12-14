module

public import Level.Count.Anchor.TestBRPartA
public import Level.Count.Anchor.TestBRPartB
public import Level.Count.Anchor.TestBRPartC
public import Level.Count.Anchor.TestBRPartE
public import Level.Count.Anchor.TestBRPartF

/-! # The unmarked estimate at binary skip 69 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

theorem spot69 : Bridge.FullAnchor 69 644 := by
  exact sectors (Sector.halves (i := 0) (l := 5) (Sector.halves (i := 0) (l := 6) (Sector.halves (i := 0) (l := 7) (Sector.halves (i := 0) (l := 8) (Sector.halves (i := 0) (l := 9) at69p0l10 at69p1l10) at69p1l9) (Sector.halves (i := 1) (l := 8) at69p2l9 at69p3l9)) (Sector.halves (i := 1) (l := 7) at69p2l8 at69p3l8)) (Sector.halves (i := 1) (l := 6) (Sector.halves (i := 2) (l := 7) at69p4l8 at69p5l8) at69p3l7))
    (Sector.halves (i := 1) (l := 5) (Sector.halves (i := 2) (l := 6) at69p4l7 at69p5l7) (Sector.halves (i := 3) (l := 6) at69p6l7 at69p7l7))
    (Sector.halves (i := 2) (l := 5) (Sector.halves (i := 4) (l := 6) at69p8l7 at69p9l7) at69p5l6)

end CollatzLocal.Narrow.TwinClaim
end
