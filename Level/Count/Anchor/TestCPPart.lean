module

public import Level.Count.Anchor.TestCPPartB
public import Level.Count.Anchor.TestCPPartC
public import Level.Count.Anchor.TestCPPartD
public import Level.Count.Anchor.TestCPPartE
public import Level.Count.Anchor.TestCPPartG
public import Level.Count.Anchor.TestCPPartH
public import Level.Count.Anchor.TestCPPartL
public import Level.Count.Anchor.TestCPPartM
public import Level.Count.Anchor.TestCPPartN
public import Level.Count.Anchor.TestCPPartO
public import Level.Count.Anchor.TestCPPartP
public import Level.Count.Anchor.TestCPPartQ
public import Level.Count.Anchor.TestCPPartR
public import Level.Count.Anchor.TestCPPartS
public import Level.Count.Anchor.TestCPPartT

/-! # The unmarked estimate at binary skip 93 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

theorem spot93 : Bridge.FullAnchor 93 644 := by
  exact sectors (Sector.halves (i := 0) (l := 5) (Sector.halves (i := 0) (l := 6) (Sector.halves (i := 0) (l := 7) (Sector.halves (i := 0) (l := 8) (Sector.halves (i := 0) (l := 9) (Sector.halves (i := 0) (l := 10) at93p0l11 at93p1l11) at93p1l10) (Sector.halves (i := 1) (l := 9) at93p2l10 at93p3l10)) (Sector.halves (i := 1) (l := 8) at93p2l9 at93p3l9)) (Sector.halves (i := 1) (l := 7) at93p2l8 at93p3l8)) (Sector.halves (i := 1) (l := 6) (Sector.halves (i := 2) (l := 7) at93p4l8 at93p5l8) (Sector.halves (i := 3) (l := 7) at93p6l8 at93p7l8)))
    (Sector.halves (i := 1) (l := 5) (Sector.halves (i := 2) (l := 6) at93p4l7 at93p5l7) (Sector.halves (i := 3) (l := 6) at93p6l7 at93p7l7))
    (Sector.halves (i := 2) (l := 5) (Sector.halves (i := 4) (l := 6) at93p8l7 at93p9l7) at93p5l6)

end CollatzLocal.Narrow.TwinClaim
end
