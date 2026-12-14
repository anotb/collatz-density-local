module

public import Level.Count.Anchor.TestEDPartB
public import Level.Count.Anchor.TestEDPartC
public import Level.Count.Anchor.TestEDPartD
public import Level.Count.Anchor.TestEDPartF
public import Level.Count.Anchor.TestEDPartH
public import Level.Count.Anchor.TestEDPartJ
public import Level.Count.Anchor.TestEDPartL
public import Level.Count.Anchor.TestEDPartN
public import Level.Count.Anchor.TestEDPartP
public import Level.Count.Anchor.TestEDPartQ
public import Level.Count.Anchor.TestEDPartS
public import Level.Count.Anchor.TestEDPartU
public import Level.Count.Anchor.TestEDPartV
public import Level.Count.Anchor.TestEDPartW
public import Level.Count.Anchor.TestEDPartX
public import Level.Count.Anchor.TestEDPartY

/-! # The unmarked estimate at binary skip 133 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

theorem spot133 : Bridge.FullAnchor 133 802 := by
  exact sectors (Sector.halves (i := 0) (l := 5) (Sector.halves (i := 0) (l := 6) (Sector.halves (i := 0) (l := 7) (Sector.halves (i := 0) (l := 8) (Sector.halves (i := 0) (l := 9) (Sector.halves (i := 0) (l := 10) at133p0l11 at133p1l11) at133p1l10) at133p1l9) (Sector.halves (i := 1) (l := 8) at133p2l9 at133p3l9)) (Sector.halves (i := 1) (l := 7) at133p2l8 at133p3l8)) (Sector.halves (i := 1) (l := 6) (Sector.halves (i := 2) (l := 7) at133p4l8 at133p5l8) at133p3l7))
    (Sector.halves (i := 1) (l := 5) (Sector.halves (i := 2) (l := 6) at133p4l7 at133p5l7) (Sector.halves (i := 3) (l := 6) at133p6l7 at133p7l7))
    (Sector.halves (i := 2) (l := 5) at133p4l6 at133p5l6)

end CollatzLocal.Narrow.TwinClaim
end
