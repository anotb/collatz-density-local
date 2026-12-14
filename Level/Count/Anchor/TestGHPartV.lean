module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAD
public import Level.Count.Angles.PrefixCY
public import Level.Count.Angles.PrefixCZ
public import Level.Count.Angles.PrefixAH
public import Level.Count.Angles.PrefixCU
public import Level.Count.Angles.PrefixAM
public import Level.Count.Angles.PrefixAP
public import Level.Count.Angles.PrefixN

/-! # The unmarked estimate at binary skip 189 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at189p8l8batch0 : List Branch :=
  [⟨17, false, 65428, [], 0x0e85⟩,
   ⟨17, false, 65430, [], 0x0e86⟩,
   ⟨17, false, 65429, [], 0x0d87⟩,
   ⟨17, true, 65432, [], 0x0d88⟩,
   ⟨17, true, 65428, [], 0x0d88⟩,
   ⟨17, true, 65430, [], 0x0e88⟩,
   ⟨17, true, 65429, [], 0x0e88⟩,
   ⟨17, true, 65431, [], 0x0e88⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p8l8batch0Ok : proved 189 823 8 8 at189p8l8batch0 := by
  apply History.verify_sound (p := prefix8p8u189) prefix8p8u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at189p8l8a18r65428 : Cell 189 823 8 8 18 false 65428 :=
  at189p8l8batch0Ok.1

theorem at189p8l8a18r65430 : Cell 189 823 8 8 18 false 65430 :=
  at189p8l8batch0Ok.2.1

theorem at189p8l8a18r65429 : Cell 189 823 8 8 18 false 65429 :=
  at189p8l8batch0Ok.2.2.1

theorem at189p8l8m18r65432 : Cell 189 823 8 8 18 true 65432 :=
  at189p8l8batch0Ok.2.2.2.1

theorem at189p8l8m18r65428 : Cell 189 823 8 8 18 true 65428 :=
  at189p8l8batch0Ok.2.2.2.2.1

theorem at189p8l8m18r65430 : Cell 189 823 8 8 18 true 65430 :=
  at189p8l8batch0Ok.2.2.2.2.2.1

theorem at189p8l8m18r65429 : Cell 189 823 8 8 18 true 65429 :=
  at189p8l8batch0Ok.2.2.2.2.2.2.1

theorem at189p8l8m18r65431 : Cell 189 823 8 8 18 true 65431 :=
  at189p8l8batch0Ok.2.2.2.2.2.2.2.1

private def at189p18l9batch0 : List Branch :=
  [⟨17, true, 65428, [], 0x0c88⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p18l9batch0Ok : proved 189 823 18 9 at189p18l9batch0 := by
  apply History.verify_sound (p := prefix18p9u189) prefix18p9u189Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at189p18l9m18r65428 : Cell 189 823 18 9 18 true 65428 :=
  at189p18l9batch0Ok.1

private def at189p19l9batch0 : List Branch :=
  [⟨17, true, 65428, [], 0x0e84⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p19l9batch0Ok : proved 189 823 19 9 at189p19l9batch0 := by
  apply History.verify_sound (p := prefix19p9u189) prefix19p9u189Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at189p19l9m18r65428 : Cell 189 823 19 9 18 true 65428 :=
  at189p19l9batch0Ok.1

private def at189p9l8batch0 : List Branch :=
  [⟨17, false, 65428, [], 0x0c88⟩,
   ⟨17, false, 65430, [], 0x0c88⟩,
   ⟨17, false, 65429, [], 0x0c88⟩,
   ⟨17, true, 65432, [], 0x0e86⟩,
   ⟨17, true, 65430, [], 0x0f86⟩,
   ⟨17, true, 65429, [], 0x0e87⟩,
   ⟨17, true, 65431, [], 0x0e87⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p9l8batch0Ok : proved 189 823 9 8 at189p9l8batch0 := by
  apply History.verify_sound (p := prefix9p8u189) prefix9p8u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at189p9l8a18r65428 : Cell 189 823 9 8 18 false 65428 :=
  at189p9l8batch0Ok.1

theorem at189p9l8a18r65430 : Cell 189 823 9 8 18 false 65430 :=
  at189p9l8batch0Ok.2.1

theorem at189p9l8a18r65429 : Cell 189 823 9 8 18 false 65429 :=
  at189p9l8batch0Ok.2.2.1

theorem at189p9l8m18r65432 : Cell 189 823 9 8 18 true 65432 :=
  at189p9l8batch0Ok.2.2.2.1

theorem at189p9l8m18r65430 : Cell 189 823 9 8 18 true 65430 :=
  at189p9l8batch0Ok.2.2.2.2.1

theorem at189p9l8m18r65429 : Cell 189 823 9 8 18 true 65429 :=
  at189p9l8batch0Ok.2.2.2.2.2.1

theorem at189p9l8m18r65431 : Cell 189 823 9 8 18 true 65431 :=
  at189p9l8batch0Ok.2.2.2.2.2.2.1

theorem at189p9l8m18r65428 : Cell 189 823 9 8 18 true 65428 :=
  (Cell.halves (i := 9) (l := 8) at189p18l9m18r65428 at189p19l9m18r65428)

private def at189p4l7batch0 : List Branch :=
  [⟨17, false, 65432, [], 0x0e86⟩,
   ⟨17, false, 65426, [], 0x0d87⟩,
   ⟨17, false, 65433, [], 0x0d87⟩,
   ⟨17, false, 65427, [], 0x0e86⟩,
   ⟨17, false, 65431, [], 0x0f87⟩,
   ⟨17, true, 65426, [], 0x0e87⟩,
   ⟨17, true, 65434, [], 0x0e86⟩,
   ⟨17, true, 65433, [], 0x0e87⟩,
   ⟨17, true, 65427, [], 0x1086⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p4l7batch0Ok : proved 189 823 4 7 at189p4l7batch0 := by
  apply History.verify_sound (p := prefix4p7u189) prefix4p7u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at189p4l7a18r65432 : Cell 189 823 4 7 18 false 65432 :=
  at189p4l7batch0Ok.1

theorem at189p4l7a18r65426 : Cell 189 823 4 7 18 false 65426 :=
  at189p4l7batch0Ok.2.1

theorem at189p4l7a18r65433 : Cell 189 823 4 7 18 false 65433 :=
  at189p4l7batch0Ok.2.2.1

theorem at189p4l7a18r65427 : Cell 189 823 4 7 18 false 65427 :=
  at189p4l7batch0Ok.2.2.2.1

theorem at189p4l7a18r65431 : Cell 189 823 4 7 18 false 65431 :=
  at189p4l7batch0Ok.2.2.2.2.1

theorem at189p4l7m18r65426 : Cell 189 823 4 7 18 true 65426 :=
  at189p4l7batch0Ok.2.2.2.2.2.1

theorem at189p4l7m18r65434 : Cell 189 823 4 7 18 true 65434 :=
  at189p4l7batch0Ok.2.2.2.2.2.2.1

theorem at189p4l7m18r65433 : Cell 189 823 4 7 18 true 65433 :=
  at189p4l7batch0Ok.2.2.2.2.2.2.2.1

theorem at189p4l7m18r65427 : Cell 189 823 4 7 18 true 65427 :=
  at189p4l7batch0Ok.2.2.2.2.2.2.2.2.1

theorem at189p4l7a18r65428 : Cell 189 823 4 7 18 false 65428 :=
  (Cell.halves (i := 4) (l := 7) at189p8l8a18r65428 at189p9l8a18r65428)

theorem at189p4l7a18r65430 : Cell 189 823 4 7 18 false 65430 :=
  (Cell.halves (i := 4) (l := 7) at189p8l8a18r65430 at189p9l8a18r65430)

theorem at189p4l7a18r65429 : Cell 189 823 4 7 18 false 65429 :=
  (Cell.halves (i := 4) (l := 7) at189p8l8a18r65429 at189p9l8a18r65429)

theorem at189p4l7m18r65432 : Cell 189 823 4 7 18 true 65432 :=
  (Cell.halves (i := 4) (l := 7) at189p8l8m18r65432 at189p9l8m18r65432)

theorem at189p4l7m18r65428 : Cell 189 823 4 7 18 true 65428 :=
  (Cell.halves (i := 4) (l := 7) at189p8l8m18r65428 at189p9l8m18r65428)

theorem at189p4l7m18r65430 : Cell 189 823 4 7 18 true 65430 :=
  (Cell.halves (i := 4) (l := 7) at189p8l8m18r65430 at189p9l8m18r65430)

theorem at189p4l7m18r65429 : Cell 189 823 4 7 18 true 65429 :=
  (Cell.halves (i := 4) (l := 7) at189p8l8m18r65429 at189p9l8m18r65429)

theorem at189p4l7m18r65431 : Cell 189 823 4 7 18 true 65431 :=
  (Cell.halves (i := 4) (l := 7) at189p8l8m18r65431 at189p9l8m18r65431)

private def at189p10l8batch0 : List Branch :=
  [⟨17, true, 65430, [], 0x0d88⟩,
   ⟨17, true, 65429, [], 0x0d88⟩,
   ⟨17, true, 65431, [], 0x0d88⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p10l8batch0Ok : proved 189 823 10 8 at189p10l8batch0 := by
  apply History.verify_sound (p := prefix10p8u189) prefix10p8u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at189p10l8m18r65430 : Cell 189 823 10 8 18 true 65430 :=
  at189p10l8batch0Ok.1

theorem at189p10l8m18r65429 : Cell 189 823 10 8 18 true 65429 :=
  at189p10l8batch0Ok.2.1

theorem at189p10l8m18r65431 : Cell 189 823 10 8 18 true 65431 :=
  at189p10l8batch0Ok.2.2.1

private def at189p11l8batch0 : List Branch :=
  [⟨17, true, 65430, [], 0x0d87⟩,
   ⟨17, true, 65429, [], 0x0e85⟩,
   ⟨17, true, 65431, [], 0x0e85⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p11l8batch0Ok : proved 189 823 11 8 at189p11l8batch0 := by
  apply History.verify_sound (p := prefix11p8u189) prefix11p8u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at189p11l8m18r65430 : Cell 189 823 11 8 18 true 65430 :=
  at189p11l8batch0Ok.1

theorem at189p11l8m18r65429 : Cell 189 823 11 8 18 true 65429 :=
  at189p11l8batch0Ok.2.1

theorem at189p11l8m18r65431 : Cell 189 823 11 8 18 true 65431 :=
  at189p11l8batch0Ok.2.2.1

private def at189p5l7batch0 : List Branch :=
  [⟨17, false, 65432, [], 0x0d87⟩,
   ⟨17, false, 65428, [], 0x0d87⟩,
   ⟨17, false, 65426, [], 0x0d86⟩,
   ⟨17, false, 65430, [], 0x0d87⟩,
   ⟨17, false, 65433, [], 0x0c87⟩,
   ⟨17, false, 65429, [], 0x0d87⟩,
   ⟨17, false, 65427, [], 0x0d87⟩,
   ⟨17, false, 65431, [], 0x0d87⟩,
   ⟨17, true, 65432, [], 0x0e87⟩,
   ⟨17, true, 65428, [], 0x0e87⟩,
   ⟨17, true, 65426, [], 0x0d87⟩,
   ⟨17, true, 65434, [], 0x0c87⟩,
   ⟨17, true, 65433, [], 0x0e85⟩,
   ⟨17, true, 65427, [], 0x0d87⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p5l7batch0Ok : proved 189 823 5 7 at189p5l7batch0 := by
  apply History.verify_sound (p := prefix5p7u189) prefix5p7u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at189p5l7a18r65432 : Cell 189 823 5 7 18 false 65432 :=
  at189p5l7batch0Ok.1

theorem at189p5l7a18r65428 : Cell 189 823 5 7 18 false 65428 :=
  at189p5l7batch0Ok.2.1

theorem at189p5l7a18r65426 : Cell 189 823 5 7 18 false 65426 :=
  at189p5l7batch0Ok.2.2.1

theorem at189p5l7a18r65430 : Cell 189 823 5 7 18 false 65430 :=
  at189p5l7batch0Ok.2.2.2.1

theorem at189p5l7a18r65433 : Cell 189 823 5 7 18 false 65433 :=
  at189p5l7batch0Ok.2.2.2.2.1

theorem at189p5l7a18r65429 : Cell 189 823 5 7 18 false 65429 :=
  at189p5l7batch0Ok.2.2.2.2.2.1

theorem at189p5l7a18r65427 : Cell 189 823 5 7 18 false 65427 :=
  at189p5l7batch0Ok.2.2.2.2.2.2.1

theorem at189p5l7a18r65431 : Cell 189 823 5 7 18 false 65431 :=
  at189p5l7batch0Ok.2.2.2.2.2.2.2.1

theorem at189p5l7m18r65432 : Cell 189 823 5 7 18 true 65432 :=
  at189p5l7batch0Ok.2.2.2.2.2.2.2.2.1

theorem at189p5l7m18r65428 : Cell 189 823 5 7 18 true 65428 :=
  at189p5l7batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at189p5l7m18r65426 : Cell 189 823 5 7 18 true 65426 :=
  at189p5l7batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at189p5l7m18r65434 : Cell 189 823 5 7 18 true 65434 :=
  at189p5l7batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at189p5l7m18r65433 : Cell 189 823 5 7 18 true 65433 :=
  at189p5l7batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at189p5l7m18r65427 : Cell 189 823 5 7 18 true 65427 :=
  at189p5l7batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at189p5l7m18r65430 : Cell 189 823 5 7 18 true 65430 :=
  (Cell.halves (i := 5) (l := 7) at189p10l8m18r65430 at189p11l8m18r65430)

theorem at189p5l7m18r65429 : Cell 189 823 5 7 18 true 65429 :=
  (Cell.halves (i := 5) (l := 7) at189p10l8m18r65429 at189p11l8m18r65429)

theorem at189p5l7m18r65431 : Cell 189 823 5 7 18 true 65431 :=
  (Cell.halves (i := 5) (l := 7) at189p10l8m18r65431 at189p11l8m18r65431)

end CollatzLocal.Narrow.TwinClaim
end
