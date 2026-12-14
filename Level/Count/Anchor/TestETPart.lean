module

public import Level.Count.Anchor.TestETPartC
public import Level.Count.Anchor.TestETPartD
public import Level.Count.Anchor.TestETPartG
public import Level.Count.Anchor.TestETPartL
public import Level.Count.Anchor.TestETPartN
public import Level.Count.Anchor.TestETPartP
public import Level.Count.Anchor.TestETPartR
public import Level.Count.Anchor.TestETPartT
public import Level.Count.Anchor.TestETPartV
public import Level.Count.Anchor.TestETPartX
public import Level.Count.Anchor.TestETPartZ
public import Level.Count.Anchor.TestETPartAB
public import Level.Count.Anchor.TestETPartAC

/-! # The unmarked estimate at binary skip 149 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

theorem spot149 : Bridge.FullAnchor 149 802 := by
  exact sectors (Sector.halves (i := 0) (l := 5) (Sector.halves (i := 0) (l := 6) (Sector.halves (i := 0) (l := 7) (Sector.halves (i := 0) (l := 8) (Sector.halves (i := 0) (l := 9) at149p0l10 at149p1l10) at149p1l9) at149p1l8) (Sector.halves (i := 1) (l := 7) at149p2l8 at149p3l8)) (Sector.halves (i := 1) (l := 6) at149p2l7 at149p3l7))
    (Sector.halves (i := 1) (l := 5) (Sector.halves (i := 2) (l := 6) at149p4l7 at149p5l7) at149p3l6)
    (Sector.halves (i := 2) (l := 5) at149p4l6 at149p5l6)

end CollatzLocal.Narrow.TwinClaim
end
