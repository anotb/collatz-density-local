module

public import Level.Count.Anchor.TestDNPartB
public import Level.Count.Anchor.TestDNPartC
public import Level.Count.Anchor.TestDNPartE
public import Level.Count.Anchor.TestDNPartG
public import Level.Count.Anchor.TestDNPartI
public import Level.Count.Anchor.TestDNPartK
public import Level.Count.Anchor.TestDNPartM
public import Level.Count.Anchor.TestDNPartO
public import Level.Count.Anchor.TestDNPartQ
public import Level.Count.Anchor.TestDNPartT
public import Level.Count.Anchor.TestDNPartW
public import Level.Count.Anchor.TestDNPartAA
public import Level.Count.Anchor.TestDNPartAC
public import Level.Count.Anchor.TestDNPartAF
public import Level.Count.Anchor.TestDNPartAJ
public import Level.Count.Anchor.TestDNPartAL
public import Level.Count.Anchor.TestDNPartAO
public import Level.Count.Anchor.TestDNPartAQ
public import Level.Count.Anchor.TestDNPartAS
public import Level.Count.Anchor.TestDNPartAT
public import Level.Count.Anchor.TestDNPartAU
public import Level.Count.Anchor.TestDNPartAW
public import Level.Count.Anchor.TestDNPartAX
public import Level.Count.Anchor.TestDNPartAY
public import Level.Count.Anchor.TestDNPartAZ
public import Level.Count.Anchor.TestDNPartBA

/-! # The unmarked estimate at binary skip 117 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

theorem spot117 : Bridge.FullAnchor 117 644 := by
  exact sectors (Sector.halves (i := 0) (l := 5) (Sector.halves (i := 0) (l := 6) (Sector.halves (i := 0) (l := 7) (Sector.halves (i := 0) (l := 8) (Sector.halves (i := 0) (l := 9) (Sector.halves (i := 0) (l := 10) (Sector.halves (i := 0) (l := 11) at117p0l12 at117p1l12) at117p1l11) (Sector.halves (i := 1) (l := 10) at117p2l11 at117p3l11)) (Sector.halves (i := 1) (l := 9) at117p2l10 at117p3l10)) (Sector.halves (i := 1) (l := 8) (Sector.halves (i := 2) (l := 9) at117p4l10 at117p5l10) at117p3l9)) (Sector.halves (i := 1) (l := 7) (Sector.halves (i := 2) (l := 8) at117p4l9 at117p5l9) (Sector.halves (i := 3) (l := 8) at117p6l9 at117p7l9))) (Sector.halves (i := 1) (l := 6) (Sector.halves (i := 2) (l := 7) at117p4l8 at117p5l8) (Sector.halves (i := 3) (l := 7) at117p6l8 at117p7l8)))
    (Sector.halves (i := 1) (l := 5) (Sector.halves (i := 2) (l := 6) (Sector.halves (i := 4) (l := 7) at117p8l8 at117p9l8) at117p5l7) (Sector.halves (i := 3) (l := 6) at117p6l7 at117p7l7))
    (Sector.halves (i := 2) (l := 5) (Sector.halves (i := 4) (l := 6) at117p8l7 at117p9l7) (Sector.halves (i := 5) (l := 6) at117p10l7 at117p11l7))

end CollatzLocal.Narrow.TwinClaim
end
