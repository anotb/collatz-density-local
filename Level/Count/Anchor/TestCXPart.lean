module

public import Level.Count.Anchor.TestCXPartA
public import Level.Count.Anchor.TestCXPartB
public import Level.Count.Anchor.TestCXPartC
public import Level.Count.Anchor.TestCXPartE
public import Level.Count.Anchor.TestCXPartG
public import Level.Count.Anchor.TestCXPartH
public import Level.Count.Anchor.TestCXPartK
public import Level.Count.Anchor.TestCXPartM
public import Level.Count.Anchor.TestCXPartO
public import Level.Count.Anchor.TestCXPartP
public import Level.Count.Anchor.TestCXPartS
public import Level.Count.Anchor.TestCXPartT
public import Level.Count.Anchor.TestCXPartU
public import Level.Count.Anchor.TestCXPartV
public import Level.Count.Anchor.TestCXPartW
public import Level.Count.Anchor.TestCXPartX
public import Level.Count.Anchor.TestCXPartY
public import Level.Count.Anchor.TestCXPartZ
public import Level.Count.Anchor.TestCXPartAA

/-! # The unmarked estimate at binary skip 101 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

theorem spot101 : Bridge.FullAnchor 101 644 := by
  exact sectors (Sector.halves (i := 0) (l := 5) (Sector.halves (i := 0) (l := 6) (Sector.halves (i := 0) (l := 7) (Sector.halves (i := 0) (l := 8) (Sector.halves (i := 0) (l := 9) (Sector.halves (i := 0) (l := 10) (Sector.halves (i := 0) (l := 11) at101p0l12 at101p1l12) at101p1l11) at101p1l10) (Sector.halves (i := 1) (l := 9) at101p2l10 at101p3l10)) (Sector.halves (i := 1) (l := 8) at101p2l9 at101p3l9)) (Sector.halves (i := 1) (l := 7) (Sector.halves (i := 2) (l := 8) at101p4l9 at101p5l9) at101p3l8)) (Sector.halves (i := 1) (l := 6) (Sector.halves (i := 2) (l := 7) at101p4l8 at101p5l8) (Sector.halves (i := 3) (l := 7) at101p6l8 at101p7l8)))
    (Sector.halves (i := 1) (l := 5) (Sector.halves (i := 2) (l := 6) (Sector.halves (i := 4) (l := 7) at101p8l8 at101p9l8) at101p5l7) (Sector.halves (i := 3) (l := 6) at101p6l7 at101p7l7))
    (Sector.halves (i := 2) (l := 5) (Sector.halves (i := 4) (l := 6) at101p8l7 at101p9l7) (Sector.halves (i := 5) (l := 6) at101p10l7 at101p11l7))

end CollatzLocal.Narrow.TwinClaim
end
