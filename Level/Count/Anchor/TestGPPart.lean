module

public import Level.Count.Anchor.TestGPPartE
public import Level.Count.Anchor.TestGPPartJ
public import Level.Count.Anchor.TestGPPartR
public import Level.Count.Anchor.TestGPPartV
public import Level.Count.Anchor.TestGPPartX
public import Level.Count.Anchor.TestGPPartZ
public import Level.Count.Anchor.TestGPPartAB
public import Level.Count.Anchor.TestGPPartAD
public import Level.Count.Anchor.TestGPPartAE

/-! # The unmarked estimate at binary skip 197 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

theorem spot197 : Bridge.FullAnchor 197 823 := by
  exact sectors (Sector.halves (i := 0) (l := 5) (Sector.halves (i := 0) (l := 6) (Sector.halves (i := 0) (l := 7) at197p0l8 at197p1l8) at197p1l7) (Sector.halves (i := 1) (l := 6) at197p2l7 at197p3l7))
    (Sector.halves (i := 1) (l := 5) at197p2l6 at197p3l6)
    (Sector.halves (i := 2) (l := 5) at197p4l6 at197p5l6)

end CollatzLocal.Narrow.TwinClaim
end
