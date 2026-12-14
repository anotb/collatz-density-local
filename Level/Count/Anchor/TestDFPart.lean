module

public import Level.Count.Anchor.TestDFPartB
public import Level.Count.Anchor.TestDFPartC
public import Level.Count.Anchor.TestDFPartE
public import Level.Count.Anchor.TestDFPartG
public import Level.Count.Anchor.TestDFPartI
public import Level.Count.Anchor.TestDFPartK
public import Level.Count.Anchor.TestDFPartM
public import Level.Count.Anchor.TestDFPartR
public import Level.Count.Anchor.TestDFPartT
public import Level.Count.Anchor.TestDFPartW
public import Level.Count.Anchor.TestDFPartY
public import Level.Count.Anchor.TestDFPartAA
public import Level.Count.Anchor.TestDFPartAC
public import Level.Count.Anchor.TestDFPartAF
public import Level.Count.Anchor.TestDFPartAH
public import Level.Count.Anchor.TestDFPartAJ
public import Level.Count.Anchor.TestDFPartAK
public import Level.Count.Anchor.TestDFPartAL
public import Level.Count.Anchor.TestDFPartAN
public import Level.Count.Anchor.TestDFPartAO
public import Level.Count.Anchor.TestDFPartAP
public import Level.Count.Anchor.TestDFPartAQ

/-! # The unmarked estimate at binary skip 109 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

theorem spot109 : Bridge.FullAnchor 109 644 := by
  exact sectors (Sector.halves (i := 0) (l := 5) (Sector.halves (i := 0) (l := 6) (Sector.halves (i := 0) (l := 7) (Sector.halves (i := 0) (l := 8) (Sector.halves (i := 0) (l := 9) (Sector.halves (i := 0) (l := 10) (Sector.halves (i := 0) (l := 11) at109p0l12 at109p1l12) at109p1l11) (Sector.halves (i := 1) (l := 10) at109p2l11 at109p3l11)) (Sector.halves (i := 1) (l := 9) at109p2l10 at109p3l10)) (Sector.halves (i := 1) (l := 8) at109p2l9 at109p3l9)) (Sector.halves (i := 1) (l := 7) (Sector.halves (i := 2) (l := 8) at109p4l9 at109p5l9) (Sector.halves (i := 3) (l := 8) at109p6l9 at109p7l9))) (Sector.halves (i := 1) (l := 6) (Sector.halves (i := 2) (l := 7) at109p4l8 at109p5l8) (Sector.halves (i := 3) (l := 7) at109p6l8 at109p7l8)))
    (Sector.halves (i := 1) (l := 5) (Sector.halves (i := 2) (l := 6) (Sector.halves (i := 4) (l := 7) at109p8l8 at109p9l8) at109p5l7) (Sector.halves (i := 3) (l := 6) at109p6l7 at109p7l7))
    (Sector.halves (i := 2) (l := 5) (Sector.halves (i := 4) (l := 6) at109p8l7 at109p9l7) (Sector.halves (i := 5) (l := 6) at109p10l7 at109p11l7))

end CollatzLocal.Narrow.TwinClaim
end
