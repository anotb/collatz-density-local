module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBA
public import Level.Count.Angles.PrefixBB
public import Level.Count.Angles.PrefixAE
public import Level.Count.Angles.PrefixBR
public import Level.Count.Angles.PrefixBT
public import Level.Count.Angles.PrefixAI
public import Level.Count.Angles.PrefixCH
public import Level.Count.Angles.PrefixCI
public import Level.Count.Angles.PrefixAN
public import Level.Count.Angles.PrefixBW
public import Level.Count.Angles.PrefixBY
public import Level.Count.Angles.PrefixAQ

/-! # The unmarked estimate at binary skip 189 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at189p16l10batch0 : List Branch :=
  [⟨17, false, 65428, [], 0x0d89⟩,
   ⟨17, false, 65430, [], 0x0d89⟩,
   ⟨17, false, 65429, [], 0x0e88⟩,
   ⟨17, true, 65430, [], 0x0f89⟩,
   ⟨17, true, 65425, [], 0x0c89⟩,
   ⟨17, true, 65429, [], 0x0f89⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p16l10batch0Ok : proved 189 823 16 10 at189p16l10batch0 := by
  apply History.verify_sound (p := prefix16p10u189) prefix16p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at189p16l10a18r65428 : Cell 189 823 16 10 18 false 65428 :=
  at189p16l10batch0Ok.1

theorem at189p16l10a18r65430 : Cell 189 823 16 10 18 false 65430 :=
  at189p16l10batch0Ok.2.1

theorem at189p16l10a18r65429 : Cell 189 823 16 10 18 false 65429 :=
  at189p16l10batch0Ok.2.2.1

theorem at189p16l10m18r65430 : Cell 189 823 16 10 18 true 65430 :=
  at189p16l10batch0Ok.2.2.2.1

theorem at189p16l10m18r65425 : Cell 189 823 16 10 18 true 65425 :=
  at189p16l10batch0Ok.2.2.2.2.1

theorem at189p16l10m18r65429 : Cell 189 823 16 10 18 true 65429 :=
  at189p16l10batch0Ok.2.2.2.2.2.1

private def at189p17l10batch0 : List Branch :=
  [⟨17, false, 65428, [], 0x0e87⟩,
   ⟨17, false, 65430, [], 0x1187⟩,
   ⟨17, false, 65429, [], 0x0d89⟩,
   ⟨17, true, 65430, [], 0x0e89⟩,
   ⟨17, true, 65425, [], 0x0c8a13800000⟩,
   ⟨17, true, 65429, [], 0x0e89⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p17l10batch0Ok : proved 189 823 17 10 at189p17l10batch0 := by
  apply History.verify_sound (p := prefix17p10u189) prefix17p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at189p17l10a18r65428 : Cell 189 823 17 10 18 false 65428 :=
  at189p17l10batch0Ok.1

theorem at189p17l10a18r65430 : Cell 189 823 17 10 18 false 65430 :=
  at189p17l10batch0Ok.2.1

theorem at189p17l10a18r65429 : Cell 189 823 17 10 18 false 65429 :=
  at189p17l10batch0Ok.2.2.1

theorem at189p17l10m18r65430 : Cell 189 823 17 10 18 true 65430 :=
  at189p17l10batch0Ok.2.2.2.1

theorem at189p17l10m18r65425 : Cell 189 823 17 10 18 true 65425 :=
  at189p17l10batch0Ok.2.2.2.2.1

theorem at189p17l10m18r65429 : Cell 189 823 17 10 18 true 65429 :=
  at189p17l10batch0Ok.2.2.2.2.2.1

private def at189p8l9batch0 : List Branch :=
  [⟨17, false, 65432, [], 0x0e87⟩,
   ⟨17, false, 65426, [], 0x0d88⟩,
   ⟨17, false, 65433, [], 0x0c88⟩,
   ⟨17, false, 65427, [], 0x0e88⟩,
   ⟨17, false, 65431, [], 0x0e88⟩,
   ⟨17, true, 65432, [], 0x0e88⟩,
   ⟨17, true, 65428, [], 0x0f89⟩,
   ⟨17, true, 65426, [], 0x0d89⟩,
   ⟨17, true, 65433, [], 0x0d89⟩,
   ⟨17, true, 65427, [], 0x0e89⟩,
   ⟨17, true, 65431, [], 0x0f89⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p8l9batch0Ok : proved 189 823 8 9 at189p8l9batch0 := by
  apply History.verify_sound (p := prefix8p9u189) prefix8p9u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at189p8l9a18r65432 : Cell 189 823 8 9 18 false 65432 :=
  at189p8l9batch0Ok.1

theorem at189p8l9a18r65426 : Cell 189 823 8 9 18 false 65426 :=
  at189p8l9batch0Ok.2.1

theorem at189p8l9a18r65433 : Cell 189 823 8 9 18 false 65433 :=
  at189p8l9batch0Ok.2.2.1

theorem at189p8l9a18r65427 : Cell 189 823 8 9 18 false 65427 :=
  at189p8l9batch0Ok.2.2.2.1

theorem at189p8l9a18r65431 : Cell 189 823 8 9 18 false 65431 :=
  at189p8l9batch0Ok.2.2.2.2.1

theorem at189p8l9m18r65432 : Cell 189 823 8 9 18 true 65432 :=
  at189p8l9batch0Ok.2.2.2.2.2.1

theorem at189p8l9m18r65428 : Cell 189 823 8 9 18 true 65428 :=
  at189p8l9batch0Ok.2.2.2.2.2.2.1

theorem at189p8l9m18r65426 : Cell 189 823 8 9 18 true 65426 :=
  at189p8l9batch0Ok.2.2.2.2.2.2.2.1

theorem at189p8l9m18r65433 : Cell 189 823 8 9 18 true 65433 :=
  at189p8l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at189p8l9m18r65427 : Cell 189 823 8 9 18 true 65427 :=
  at189p8l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at189p8l9m18r65431 : Cell 189 823 8 9 18 true 65431 :=
  at189p8l9batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at189p8l9a18r65428 : Cell 189 823 8 9 18 false 65428 :=
  (Cell.halves (i := 8) (l := 9) at189p16l10a18r65428 at189p17l10a18r65428)

theorem at189p8l9a18r65430 : Cell 189 823 8 9 18 false 65430 :=
  (Cell.halves (i := 8) (l := 9) at189p16l10a18r65430 at189p17l10a18r65430)

theorem at189p8l9a18r65429 : Cell 189 823 8 9 18 false 65429 :=
  (Cell.halves (i := 8) (l := 9) at189p16l10a18r65429 at189p17l10a18r65429)

theorem at189p8l9m18r65430 : Cell 189 823 8 9 18 true 65430 :=
  (Cell.halves (i := 8) (l := 9) at189p16l10m18r65430 at189p17l10m18r65430)

theorem at189p8l9m18r65425 : Cell 189 823 8 9 18 true 65425 :=
  (Cell.halves (i := 8) (l := 9) at189p16l10m18r65425 at189p17l10m18r65425)

theorem at189p8l9m18r65429 : Cell 189 823 8 9 18 true 65429 :=
  (Cell.halves (i := 8) (l := 9) at189p16l10m18r65429 at189p17l10m18r65429)

private def at189p18l10batch0 : List Branch :=
  [⟨17, false, 65429, [], 0x0d89⟩,
   ⟨17, true, 65428, [], 0x0f88⟩,
   ⟨17, true, 65430, [], 0x0d8b158000001480000013800000⟩,
   ⟨17, true, 65429, [], 0x0e8a1480000013800000⟩,
   ⟨17, true, 65431, [], 0x0e88⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p18l10batch0Ok : proved 189 823 18 10 at189p18l10batch0 := by
  apply History.verify_sound (p := prefix18p10u189) prefix18p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at189p18l10a18r65429 : Cell 189 823 18 10 18 false 65429 :=
  at189p18l10batch0Ok.1

theorem at189p18l10m18r65428 : Cell 189 823 18 10 18 true 65428 :=
  at189p18l10batch0Ok.2.1

theorem at189p18l10m18r65430 : Cell 189 823 18 10 18 true 65430 :=
  at189p18l10batch0Ok.2.2.1

theorem at189p18l10m18r65429 : Cell 189 823 18 10 18 true 65429 :=
  at189p18l10batch0Ok.2.2.2.1

theorem at189p18l10m18r65431 : Cell 189 823 18 10 18 true 65431 :=
  at189p18l10batch0Ok.2.2.2.2.1

private def at189p19l10batch0 : List Branch :=
  [⟨17, false, 65429, [], 0x0e87⟩,
   ⟨17, true, 65428, [], 0x0e89⟩,
   ⟨17, true, 65430, [], 0x0e89⟩,
   ⟨17, true, 65429, [], 0x0e89⟩,
   ⟨17, true, 65431, [], 0x0e89⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p19l10batch0Ok : proved 189 823 19 10 at189p19l10batch0 := by
  apply History.verify_sound (p := prefix19p10u189) prefix19p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at189p19l10a18r65429 : Cell 189 823 19 10 18 false 65429 :=
  at189p19l10batch0Ok.1

theorem at189p19l10m18r65428 : Cell 189 823 19 10 18 true 65428 :=
  at189p19l10batch0Ok.2.1

theorem at189p19l10m18r65430 : Cell 189 823 19 10 18 true 65430 :=
  at189p19l10batch0Ok.2.2.1

theorem at189p19l10m18r65429 : Cell 189 823 19 10 18 true 65429 :=
  at189p19l10batch0Ok.2.2.2.1

theorem at189p19l10m18r65431 : Cell 189 823 19 10 18 true 65431 :=
  at189p19l10batch0Ok.2.2.2.2.1

private def at189p9l9batch0 : List Branch :=
  [⟨17, false, 65432, [], 0x0c89⟩,
   ⟨17, false, 65428, [], 0x0d89⟩,
   ⟨17, false, 65426, [], 0x0d89⟩,
   ⟨17, false, 65430, [], 0x0d89⟩,
   ⟨17, false, 65433, [], 0x0c87⟩,
   ⟨17, false, 65427, [], 0x0e87⟩,
   ⟨17, false, 65431, [], 0x0e87⟩,
   ⟨17, true, 65432, [], 0x0e89⟩,
   ⟨17, true, 65426, [], 0x0e88⟩,
   ⟨17, true, 65425, [], 0x0c89⟩,
   ⟨17, true, 65433, [], 0x0d88⟩,
   ⟨17, true, 65427, [], 0x0e88⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p9l9batch0Ok : proved 189 823 9 9 at189p9l9batch0 := by
  apply History.verify_sound (p := prefix9p9u189) prefix9p9u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at189p9l9a18r65432 : Cell 189 823 9 9 18 false 65432 :=
  at189p9l9batch0Ok.1

theorem at189p9l9a18r65428 : Cell 189 823 9 9 18 false 65428 :=
  at189p9l9batch0Ok.2.1

theorem at189p9l9a18r65426 : Cell 189 823 9 9 18 false 65426 :=
  at189p9l9batch0Ok.2.2.1

theorem at189p9l9a18r65430 : Cell 189 823 9 9 18 false 65430 :=
  at189p9l9batch0Ok.2.2.2.1

theorem at189p9l9a18r65433 : Cell 189 823 9 9 18 false 65433 :=
  at189p9l9batch0Ok.2.2.2.2.1

theorem at189p9l9a18r65427 : Cell 189 823 9 9 18 false 65427 :=
  at189p9l9batch0Ok.2.2.2.2.2.1

theorem at189p9l9a18r65431 : Cell 189 823 9 9 18 false 65431 :=
  at189p9l9batch0Ok.2.2.2.2.2.2.1

theorem at189p9l9m18r65432 : Cell 189 823 9 9 18 true 65432 :=
  at189p9l9batch0Ok.2.2.2.2.2.2.2.1

theorem at189p9l9m18r65426 : Cell 189 823 9 9 18 true 65426 :=
  at189p9l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at189p9l9m18r65425 : Cell 189 823 9 9 18 true 65425 :=
  at189p9l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at189p9l9m18r65433 : Cell 189 823 9 9 18 true 65433 :=
  at189p9l9batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at189p9l9m18r65427 : Cell 189 823 9 9 18 true 65427 :=
  at189p9l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at189p9l9a18r65429 : Cell 189 823 9 9 18 false 65429 :=
  (Cell.halves (i := 9) (l := 9) at189p18l10a18r65429 at189p19l10a18r65429)

theorem at189p9l9m18r65428 : Cell 189 823 9 9 18 true 65428 :=
  (Cell.halves (i := 9) (l := 9) at189p18l10m18r65428 at189p19l10m18r65428)

theorem at189p9l9m18r65430 : Cell 189 823 9 9 18 true 65430 :=
  (Cell.halves (i := 9) (l := 9) at189p18l10m18r65430 at189p19l10m18r65430)

theorem at189p9l9m18r65429 : Cell 189 823 9 9 18 true 65429 :=
  (Cell.halves (i := 9) (l := 9) at189p18l10m18r65429 at189p19l10m18r65429)

theorem at189p9l9m18r65431 : Cell 189 823 9 9 18 true 65431 :=
  (Cell.halves (i := 9) (l := 9) at189p18l10m18r65431 at189p19l10m18r65431)

private def at189p20l10batch0 : List Branch :=
  [⟨17, true, 65430, [], 0x0f88⟩,
   ⟨17, true, 65429, [], 0x0e89⟩,
   ⟨17, true, 65431, [], 0x0e89⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p20l10batch0Ok : proved 189 823 20 10 at189p20l10batch0 := by
  apply History.verify_sound (p := prefix20p10u189) prefix20p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at189p20l10m18r65430 : Cell 189 823 20 10 18 true 65430 :=
  at189p20l10batch0Ok.1

theorem at189p20l10m18r65429 : Cell 189 823 20 10 18 true 65429 :=
  at189p20l10batch0Ok.2.1

theorem at189p20l10m18r65431 : Cell 189 823 20 10 18 true 65431 :=
  at189p20l10batch0Ok.2.2.1

private def at189p21l10batch0 : List Branch :=
  [⟨17, true, 65430, [], 0x0e89⟩,
   ⟨17, true, 65429, [], 0x0d8a13800000⟩,
   ⟨17, true, 65431, [], 0x0c8c1780000016800000158000001480000013800000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p21l10batch0Ok : proved 189 823 21 10 at189p21l10batch0 := by
  apply History.verify_sound (p := prefix21p10u189) prefix21p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at189p21l10m18r65430 : Cell 189 823 21 10 18 true 65430 :=
  at189p21l10batch0Ok.1

theorem at189p21l10m18r65429 : Cell 189 823 21 10 18 true 65429 :=
  at189p21l10batch0Ok.2.1

theorem at189p21l10m18r65431 : Cell 189 823 21 10 18 true 65431 :=
  at189p21l10batch0Ok.2.2.1

private def at189p10l9batch0 : List Branch :=
  [⟨17, false, 65430, [], 0x0e88⟩,
   ⟨17, false, 65429, [], 0x0d89⟩,
   ⟨17, true, 65432, [], 0x0e88⟩,
   ⟨17, true, 65428, [], 0x0f88⟩,
   ⟨17, true, 65427, [], 0x0e87⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p10l9batch0Ok : proved 189 823 10 9 at189p10l9batch0 := by
  apply History.verify_sound (p := prefix10p9u189) prefix10p9u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at189p10l9a18r65430 : Cell 189 823 10 9 18 false 65430 :=
  at189p10l9batch0Ok.1

theorem at189p10l9a18r65429 : Cell 189 823 10 9 18 false 65429 :=
  at189p10l9batch0Ok.2.1

theorem at189p10l9m18r65432 : Cell 189 823 10 9 18 true 65432 :=
  at189p10l9batch0Ok.2.2.1

theorem at189p10l9m18r65428 : Cell 189 823 10 9 18 true 65428 :=
  at189p10l9batch0Ok.2.2.2.1

theorem at189p10l9m18r65427 : Cell 189 823 10 9 18 true 65427 :=
  at189p10l9batch0Ok.2.2.2.2.1

theorem at189p10l9m18r65430 : Cell 189 823 10 9 18 true 65430 :=
  (Cell.halves (i := 10) (l := 9) at189p20l10m18r65430 at189p21l10m18r65430)

theorem at189p10l9m18r65429 : Cell 189 823 10 9 18 true 65429 :=
  (Cell.halves (i := 10) (l := 9) at189p20l10m18r65429 at189p21l10m18r65429)

theorem at189p10l9m18r65431 : Cell 189 823 10 9 18 true 65431 :=
  (Cell.halves (i := 10) (l := 9) at189p20l10m18r65431 at189p21l10m18r65431)

private def at189p22l10batch0 : List Branch :=
  [⟨17, true, 65430, [], 0x0e89⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p22l10batch0Ok : proved 189 823 22 10 at189p22l10batch0 := by
  apply History.verify_sound (p := prefix22p10u189) prefix22p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at189p22l10m18r65430 : Cell 189 823 22 10 18 true 65430 :=
  at189p22l10batch0Ok.1

private def at189p23l10batch0 : List Branch :=
  [⟨17, true, 65430, [], 0x0c8b1480000013800000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p23l10batch0Ok : proved 189 823 23 10 at189p23l10batch0 := by
  apply History.verify_sound (p := prefix23p10u189) prefix23p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at189p23l10m18r65430 : Cell 189 823 23 10 18 true 65430 :=
  at189p23l10batch0Ok.1

private def at189p11l9batch0 : List Branch :=
  [⟨17, false, 65430, [], 0x0d88⟩,
   ⟨17, false, 65429, [], 0x0d88⟩,
   ⟨17, true, 65432, [], 0x0e87⟩,
   ⟨17, true, 65428, [], 0x0f87⟩,
   ⟨17, true, 65429, [], 0x0e89⟩,
   ⟨17, true, 65427, [], 0x0d89⟩,
   ⟨17, true, 65431, [], 0x0e89⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p11l9batch0Ok : proved 189 823 11 9 at189p11l9batch0 := by
  apply History.verify_sound (p := prefix11p9u189) prefix11p9u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at189p11l9a18r65430 : Cell 189 823 11 9 18 false 65430 :=
  at189p11l9batch0Ok.1

theorem at189p11l9a18r65429 : Cell 189 823 11 9 18 false 65429 :=
  at189p11l9batch0Ok.2.1

theorem at189p11l9m18r65432 : Cell 189 823 11 9 18 true 65432 :=
  at189p11l9batch0Ok.2.2.1

theorem at189p11l9m18r65428 : Cell 189 823 11 9 18 true 65428 :=
  at189p11l9batch0Ok.2.2.2.1

theorem at189p11l9m18r65429 : Cell 189 823 11 9 18 true 65429 :=
  at189p11l9batch0Ok.2.2.2.2.1

theorem at189p11l9m18r65427 : Cell 189 823 11 9 18 true 65427 :=
  at189p11l9batch0Ok.2.2.2.2.2.1

theorem at189p11l9m18r65431 : Cell 189 823 11 9 18 true 65431 :=
  at189p11l9batch0Ok.2.2.2.2.2.2.1

theorem at189p11l9m18r65430 : Cell 189 823 11 9 18 true 65430 :=
  (Cell.halves (i := 11) (l := 9) at189p22l10m18r65430 at189p23l10m18r65430)

end CollatzLocal.Narrow.TwinClaim
end
