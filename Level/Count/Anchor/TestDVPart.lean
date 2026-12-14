module

public import Level.Count.Anchor.TestDVPartB
public import Level.Count.Anchor.TestDVPartC
public import Level.Count.Anchor.TestDVPartD
public import Level.Count.Anchor.TestDVPartE
public import Level.Count.Anchor.TestDVPartF
public import Level.Count.Anchor.TestDVPartH
public import Level.Count.Anchor.TestDVPartJ
public import Level.Count.Anchor.TestDVPartM
public import Level.Count.Anchor.TestDVPartN
public import Level.Count.Anchor.TestDVPartP
public import Level.Count.Anchor.TestDVPartQ
public import Level.Count.Anchor.TestDVPartS
public import Level.Count.Anchor.TestDVPartT
public import Level.Count.Anchor.TestDVPartU
public import Level.Count.Anchor.TestDVPartV
public import Level.Count.Anchor.TestDVPartW
public import Level.Count.Anchor.TestDVPartX

/-! # The unmarked estimate at binary skip 125 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

theorem spot125 : Bridge.FullAnchor 125 794 := by
  exact sectors (Sector.halves (i := 0) (l := 5) (Sector.halves (i := 0) (l := 6) (Sector.halves (i := 0) (l := 7) (Sector.halves (i := 0) (l := 8) (Sector.halves (i := 0) (l := 9) (Sector.halves (i := 0) (l := 10) at125p0l11 at125p1l11) at125p1l10) (Sector.halves (i := 1) (l := 9) at125p2l10 at125p3l10)) (Sector.halves (i := 1) (l := 8) at125p2l9 at125p3l9)) (Sector.halves (i := 1) (l := 7) at125p2l8 at125p3l8)) (Sector.halves (i := 1) (l := 6) (Sector.halves (i := 2) (l := 7) at125p4l8 at125p5l8) at125p3l7))
    (Sector.halves (i := 1) (l := 5) (Sector.halves (i := 2) (l := 6) at125p4l7 at125p5l7) (Sector.halves (i := 3) (l := 6) at125p6l7 at125p7l7))
    (Sector.halves (i := 2) (l := 5) (Sector.halves (i := 4) (l := 6) at125p8l7 at125p9l7) at125p5l6)

end CollatzLocal.Narrow.TwinClaim
end
