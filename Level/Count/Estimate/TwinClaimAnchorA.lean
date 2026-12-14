module

public import Level.Count.Estimate.TwinClaimAnchorAA
public import Level.Count.Estimate.TwinClaimAnchorAB
public import Level.Count.Estimate.TwinClaimAnchorAC
public import Level.Count.Estimate.TwinClaimAnchorAD
public import Level.Count.Estimate.TwinClaimAnchorAE
public import Level.Count.Estimate.TwinClaimAnchorAF
public import Level.Count.Estimate.TwinClaimAnchorAG

/-! # The unmarked estimate at binary skip 61 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
set_option linter.style.longLine false

theorem spot61 : Bridge.FullAnchor 61 644 := by
  exact sectors (Sector.halves (i := 0) (l := 5) (Sector.halves (i := 0) (l := 6) (Sector.halves (i := 0) (l := 7) (Sector.halves (i := 0) (l := 8) (Sector.halves (i := 0) (l := 9) at61p0l10 at61p1l10) at61p1l9) (Sector.halves (i := 1) (l := 8) at61p2l9 at61p3l9)) (Sector.halves (i := 1) (l := 7) at61p2l8 at61p3l8)) (Sector.halves (i := 1) (l := 6) (Sector.halves (i := 2) (l := 7) at61p4l8 at61p5l8) at61p3l7))
    (Sector.halves (i := 1) (l := 5) (Sector.halves (i := 2) (l := 6) at61p4l7 at61p5l7) (Sector.halves (i := 3) (l := 6) at61p6l7 at61p7l7))
    (Sector.halves (i := 2) (l := 5) at61p4l6 at61p5l6)

end CollatzLocal.Narrow.TwinClaim
end
