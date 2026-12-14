module

public import Level.Count.Anchor.TestCHPartA
public import Level.Count.Anchor.TestCHPartB
public import Level.Count.Anchor.TestCHPartC
public import Level.Count.Anchor.TestCHPartD
public import Level.Count.Anchor.TestCHPartG
public import Level.Count.Anchor.TestCHPartH
public import Level.Count.Anchor.TestCHPartI
public import Level.Count.Anchor.TestCHPartK
public import Level.Count.Anchor.TestCHPartL
public import Level.Count.Anchor.TestCHPartM
public import Level.Count.Anchor.TestCHPartN

/-! # The unmarked estimate at binary skip 85 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

theorem spot85 : Bridge.FullAnchor 85 644 := by
  exact sectors (Sector.halves (i := 0) (l := 5) (Sector.halves (i := 0) (l := 6) (Sector.halves (i := 0) (l := 7) (Sector.halves (i := 0) (l := 8) (Sector.halves (i := 0) (l := 9) (Sector.halves (i := 0) (l := 10) at85p0l11 at85p1l11) at85p1l10) at85p1l9) (Sector.halves (i := 1) (l := 8) at85p2l9 at85p3l9)) (Sector.halves (i := 1) (l := 7) at85p2l8 at85p3l8)) (Sector.halves (i := 1) (l := 6) (Sector.halves (i := 2) (l := 7) at85p4l8 at85p5l8) at85p3l7))
    (Sector.halves (i := 1) (l := 5) (Sector.halves (i := 2) (l := 6) at85p4l7 at85p5l7) (Sector.halves (i := 3) (l := 6) at85p6l7 at85p7l7))
    (Sector.halves (i := 2) (l := 5) (Sector.halves (i := 4) (l := 6) at85p8l7 at85p9l7) at85p5l6)

end CollatzLocal.Narrow.TwinClaim
end
