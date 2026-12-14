module

public import Level.Count.Anchor.TestBZPartA
public import Level.Count.Anchor.TestBZPartB
public import Level.Count.Anchor.TestBZPartC
public import Level.Count.Anchor.TestBZPartD
public import Level.Count.Anchor.TestBZPartE
public import Level.Count.Anchor.TestBZPartG
public import Level.Count.Anchor.TestBZPartH
public import Level.Count.Anchor.TestBZPartI

/-! # The unmarked estimate at binary skip 77 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

theorem spot77 : Bridge.FullAnchor 77 644 := by
  exact sectors (Sector.halves (i := 0) (l := 5) (Sector.halves (i := 0) (l := 6) (Sector.halves (i := 0) (l := 7) (Sector.halves (i := 0) (l := 8) (Sector.halves (i := 0) (l := 9) (Sector.halves (i := 0) (l := 10) at77p0l11 at77p1l11) at77p1l10) at77p1l9) (Sector.halves (i := 1) (l := 8) at77p2l9 at77p3l9)) (Sector.halves (i := 1) (l := 7) at77p2l8 at77p3l8)) (Sector.halves (i := 1) (l := 6) (Sector.halves (i := 2) (l := 7) at77p4l8 at77p5l8) at77p3l7))
    (Sector.halves (i := 1) (l := 5) (Sector.halves (i := 2) (l := 6) at77p4l7 at77p5l7) (Sector.halves (i := 3) (l := 6) at77p6l7 at77p7l7))
    (Sector.halves (i := 2) (l := 5) (Sector.halves (i := 4) (l := 6) at77p8l7 at77p9l7) at77p5l6)

end CollatzLocal.Narrow.TwinClaim
end
