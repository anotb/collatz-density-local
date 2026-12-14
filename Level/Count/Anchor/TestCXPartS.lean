module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixF
public import Level.Count.Anchor.TestCXPartQ
public import Level.Count.Anchor.TestCXPartR
public import Level.Count.Angles.PrefixBA
public import Level.Count.Angles.PrefixBB
public import Level.Count.Angles.PrefixAE
public import Level.Count.Angles.PrefixAI

/-! # The unmarked estimate at binary skip 101 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at101p3l8batch0 : List Branch :=
  [⟨2, false, 0, [(11, 0), (8, 32), (8, 16), (8, 8), (11, 184), (11, 452), (10, 100), (8, 20), (10, 44), (7, 28), (11, 450), (8, 34), (8, 18), (10, 114), (10, 186), (10, 122), (9, 6), (10, 70), (17, 32710), (9, 102), (7, 22), (10, 142), (10, 238), (7, 30)], 0x000100010a4b00000a4b0a4c000000000c4d0c4b00000c4c0c4d000000000b4b0b4c0000000000010b4c0b4b00000000000000000000000100010b4b0b4c00000b4b0b4c00000000000000010e500000104e00000f4f00000e4d00000d4d00000c4c00000c4c0c4d0000000000010000000100000000000000000b4c0b4b00000001000000010b4b0b4c0000000000000b4b0b4c00000a4b00000b4c0b4b00000a4c0000000000000a4b0b4c0b4a000000000a4b0a4c000000000b4a0b4c00000b4b0b4c000000000b4b0b4c00000b4c0d4d0d4b00000c4c0000000000000000000000000a4c000100000a4b0a4b0000000000010000000100010b4c00000b4c0c4c0c4b0000000000000b4b0b4c00000b4c0b4b000000000000000000000000000000010a4b0b4b0b4c000000000a4b0001000000000c4c0c4d00000b4c00000b4b0b4c000000000a4c0c4d0c4b00000b4c000000000000000000000b4a0b4c00000b4b0b4c000000000a4b0b4a0b4c000000000000000100000a4b000100000a4b0b4b0b4c00000000000000010b4c00000b4b0b4c000000000b4b0b4c00000b4c0c4c0c4b00000000000000000000000000000b4c0b4b00000b4c0b4c000000000b4c000100000b4b0b4c0000000000000b4c0b4b00000a4b00000b4c0b4b00000b4d0b4c00000000000000000a4a0a4c00000a4b0b4c0b4b0000000000000001000000000a4b0a4c00000a4b0b4a0b4c0000000000000001000000010c4f104e00000f4b00000e4e00000d4d00000c4d00000b4c00000b4c0c4c0c4b0000000000000b4b0b4c00000b4c000100000000000000000000000000000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at101p3l8batch0Ok : proved 101 644 3 8 at101p3l8batch0 := by
  apply History.verify_sound (p := prefix3p8u101) prefix3p8u101Eq
  · decide +kernel
  · exact ⟨⟨(Cell.halves (i := 3) (l := 8) at101p6l9a11r0 at101p7l9a11r0), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9a8r32 at101p7l9a8r32), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9a8r16 at101p7l9a8r16), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9a8r8 at101p7l9a8r8), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9a11r184 at101p7l9a11r184), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9a11r452 at101p7l9a11r452), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9a10r100 at101p7l9a10r100), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9a8r20 at101p7l9a8r20), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9a10r44 at101p7l9a10r44), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9a7r28 at101p7l9a7r28), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9a11r450 at101p7l9a11r450), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9a8r34 at101p7l9a8r34), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9a8r18 at101p7l9a8r18), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9a10r114 at101p7l9a10r114), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9a10r186 at101p7l9a10r186), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9a10r122 at101p7l9a10r122), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9a9r6 at101p7l9a9r6), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9a10r70 at101p7l9a10r70), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9a17r32710 at101p7l9a17r32710), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9a9r102 at101p7l9a9r102), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9a7r22 at101p7l9a7r22), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9a10r142 at101p7l9a10r142), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9a10r238 at101p7l9a10r238), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9a7r30 at101p7l9a7r30), True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, True.intro⟩

theorem at101p3l8a3r0 : Cell 101 644 3 8 3 false 0 :=
  at101p3l8batch0Ok.1

private def at101p3l8batch1 : List Branch :=
  [⟨2, false, 1, [(7, 1), (7, 17), (10, 201), (10, 185), (8, 5), (7, 13), (9, 93), (10, 253), (5, 3), (10, 71), (8, 39), (8, 23), (11, 183), (7, 15), (10, 31)], 0x0b4d0b4c00000b4b0b4c000000000c4f104d00000c4e00000c4e00000d4d00000c4c00000c4b0c4d000000000b4b0b4c0000000000000b4c0b4c00000b4c0b4b000000000b4b0b4c00000001000000000000000100000b4c0b4c00000b4b0b4c000000000b4c000100000b4c0b4b0000000000000001000000010d4d0d4d00000c4c00000b4c0000000100000b4b0b4c00000c4b0c4c00000c4c0c4d00000000000000000000000000000001000000010c4c0c4b00000b4c000000000c4c0c4b00000b4c00000b4c0c4d0c4b000000000000000000010b4b0b4c00000a4c000000000000000100000b4b0b4c00000b4a0b4c000000000a4b0a4b000000000b4c0b4b00000a4c00000b4a0b4c00000b4c0b4b00000000000000000a4b0b4a0b4c000000000a4b0b4c0b4b00000000000000010000000000000b4c0b4c00000c4b0c4d00000b4c0000000000010b4c0b4b0000000000000b4c0b4d00000a4b00000b4b0b4c00000b4c0b4b00000000000000000a4a0b4c0b4b000000000a4c0b4b0b4c00000000000000010b4b0b4c000000000b4c0b4b00000c4b0c4c00000c4d0c4c000000000000000000000000000100010000000000000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at101p3l8batch1Ok : proved 101 644 3 8 at101p3l8batch1 := by
  apply History.verify_sound (p := prefix3p8u101) prefix3p8u101Eq
  · decide +kernel
  · exact ⟨⟨(Cell.halves (i := 3) (l := 8) at101p6l9a7r1 at101p7l9a7r1), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9a7r17 at101p7l9a7r17), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9a10r201 at101p7l9a10r201), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9a10r185 at101p7l9a10r185), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9a8r5 at101p7l9a8r5), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9a7r13 at101p7l9a7r13), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9a9r93 at101p7l9a9r93), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9a10r253 at101p7l9a10r253), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9a5r3 at101p7l9a5r3), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9a10r71 at101p7l9a10r71), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9a8r39 at101p7l9a8r39), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9a8r23 at101p7l9a8r23), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9a11r183 at101p7l9a11r183), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9a7r15 at101p7l9a7r15), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9a10r31 at101p7l9a10r31), True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, True.intro⟩

theorem at101p3l8a3r1 : Cell 101 644 3 8 3 false 1 :=
  at101p3l8batch1Ok.1

private def at101p3l8batch2 : List Branch :=
  [⟨2, true, 0, [(7, 0), (10, 208), (10, 112), (7, 8), (10, 184), (10, 4), (17, 32708), (7, 20), (9, 76), (9, 108), (7, 28), (5, 2), (12, 454), (17, 32710), (9, 38), (9, 102), (10, 86), (10, 182), (7, 14), (7, 30)], 0x0001000100000b4c0b4b00000b4c0b4b0000000000010a4b000000000c4b0c4c00000b4c0000000100000b4b0b4c00000c4c0c4b00000b4c0000000000000000000100010000000111500000104f00000f4d00000e4e00000d4c0000000100000c4d0c4c000000000b4c0c4b0c4c0000000000000b4c0c4c0c4d000000000c4c0c4c00000c4d0c4d000000000000000000000000000000010000000100010a4b0a4c0000000000010b4c0b4b00000c4b0c4c00000c4d0c4c00000000000000000000000000010a4b0a4c00000a4c0b4b0b4c0000000000000001114f0000104f00000f4e00000e4d00000d4c00000c4d00000c4c0c4b000000000c4d0c4b00000b4c000000000b4b0c4c0c4d000000000001000000000000000000000b4c0b4b00000b4c0b4b0000000000010b4c0b4b0000000000000b4c0b4b00000a4c00000b4c0c4b0c4d000000000b4c0b4b0000000000000000000100000a4b000100000a4b0a4b0000000000010b4c0b4b000000000b4c0b4b00000b4c0b4c000000000000000000010000000000000000⟩,
   ⟨2, true, 1, [(5, 1), (7, 5), (7, 21), (7, 13), (10, 93), (8, 61), (9, 3), (9, 67), (9, 19), (9, 51), (7, 11), (7, 27), (10, 7), (10, 39), (7, 23), (7, 15), (10, 223), (10, 255)], 0x00010b4c0b4b000000000c50114e00000e4f00000e4f00000e4d00000d4c00000c4d00000b4c00000b4b0b4c00000000000000010b4c0b4b000000000b4b0b4c00000a4b0000000000000001000000010a4b0b4c0b4b000000000a4c0001000000000f50114e00000f4f00000f4f00000e4d00000d4c00000c4c00000c4b0c4d000000000b4c0b4c000000000c4b0c4d00000c4c0c4d000000000001000000000000000000000001000100000a4b0b4c0c4d0c4b000000000000000100000c4c0c4c00000c4d0c4b000000000a4c00000001000000000b4b0b4c00000b4b0b4c000000000a4c0b4c0b4c000000000000000100010000000000000000000000010b4c0b4d0000000100000b4b0b4c00000a4b000000000000000100000001000100000000000100000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at101p3l8batch2Ok : proved 101 644 3 8 at101p3l8batch2 := by
  apply History.verify_sound (p := prefix3p8u101) prefix3p8u101Eq
  · decide +kernel
  · exact ⟨⟨(Cell.halves (i := 3) (l := 8) at101p6l9m7r0 at101p7l9m7r0), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9m10r208 at101p7l9m10r208), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9m10r112 at101p7l9m10r112), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9m7r8 at101p7l9m7r8), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9m10r184 at101p7l9m10r184), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9m10r4 at101p7l9m10r4), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9m17r32708 at101p7l9m17r32708), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9m7r20 at101p7l9m7r20), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9m9r76 at101p7l9m9r76), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9m9r108 at101p7l9m9r108), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9m7r28 at101p7l9m7r28), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9m5r2 at101p7l9m5r2), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9m12r454 at101p7l9m12r454), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9m17r32710 at101p7l9m17r32710), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9m9r38 at101p7l9m9r38), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9m9r102 at101p7l9m9r102), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9m10r86 at101p7l9m10r86), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9m10r182 at101p7l9m10r182), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9m7r14 at101p7l9m7r14), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9m7r30 at101p7l9m7r30), True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨(Cell.halves (i := 3) (l := 8) at101p6l9m5r1 at101p7l9m5r1), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9m7r5 at101p7l9m7r5), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9m7r21 at101p7l9m7r21), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9m7r13 at101p7l9m7r13), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9m10r93 at101p7l9m10r93), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9m8r61 at101p7l9m8r61), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9m9r3 at101p7l9m9r3), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9m9r67 at101p7l9m9r67), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9m9r19 at101p7l9m9r19), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9m9r51 at101p7l9m9r51), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9m7r11 at101p7l9m7r11), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9m7r27 at101p7l9m7r27), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9m10r7 at101p7l9m10r7), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9m10r39 at101p7l9m10r39), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9m7r23 at101p7l9m7r23), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9m7r15 at101p7l9m7r15), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9m10r223 at101p7l9m10r223), ⟨(Cell.halves (i := 3) (l := 8) at101p6l9m10r255 at101p7l9m10r255), True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, True.intro⟩⟩

theorem at101p3l8m3r0 : Cell 101 644 3 8 3 true 0 :=
  at101p3l8batch2Ok.1

theorem at101p3l8m3r1 : Cell 101 644 3 8 3 true 1 :=
  at101p3l8batch2Ok.2.1

theorem at101p3l8 : Sector 101 644 3 8 :=
  roots at101p3l8a3r0 at101p3l8a3r1 at101p3l8m3r0 at101p3l8m3r1

private def at101p16l10batch0 : List Branch :=
  [⟨16, true, 32708, [], 0x0b4d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at101p16l10batch0Ok : proved 101 644 16 10 at101p16l10batch0 := by
  apply History.verify_sound (p := prefix16p10u101) prefix16p10u101Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at101p16l10m17r32708 : Cell 101 644 16 10 17 true 32708 :=
  at101p16l10batch0Ok.1

private def at101p17l10batch0 : List Branch :=
  [⟨16, true, 32708, [], 0x0a51⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at101p17l10batch0Ok : proved 101 644 17 10 at101p17l10batch0 := by
  apply History.verify_sound (p := prefix17p10u101) prefix17p10u101Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at101p17l10m17r32708 : Cell 101 644 17 10 17 true 32708 :=
  at101p17l10batch0Ok.1

private def at101p8l9batch0 : List Branch :=
  [⟨16, false, 32708, [], 0x0a51⟩,
   ⟨16, true, 32706, [], 0x0a50⟩,
   ⟨16, true, 32705, [], 0x0a4f⟩,
   ⟨16, true, 32709, [], 0x0b50⟩,
   ⟨16, true, 32707, [], 0x0b50⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at101p8l9batch0Ok : proved 101 644 8 9 at101p8l9batch0 := by
  apply History.verify_sound (p := prefix8p9u101) prefix8p9u101Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at101p8l9a17r32708 : Cell 101 644 8 9 17 false 32708 :=
  at101p8l9batch0Ok.1

theorem at101p8l9m17r32706 : Cell 101 644 8 9 17 true 32706 :=
  at101p8l9batch0Ok.2.1

theorem at101p8l9m17r32705 : Cell 101 644 8 9 17 true 32705 :=
  at101p8l9batch0Ok.2.2.1

theorem at101p8l9m17r32709 : Cell 101 644 8 9 17 true 32709 :=
  at101p8l9batch0Ok.2.2.2.1

theorem at101p8l9m17r32707 : Cell 101 644 8 9 17 true 32707 :=
  at101p8l9batch0Ok.2.2.2.2.1

theorem at101p8l9m17r32708 : Cell 101 644 8 9 17 true 32708 :=
  (Cell.halves (i := 8) (l := 9) at101p16l10m17r32708 at101p17l10m17r32708)

private def at101p9l9batch0 : List Branch :=
  [⟨16, false, 32708, [], 0x0a4f⟩,
   ⟨16, true, 32708, [], 0x0b50⟩,
   ⟨16, true, 32706, [], 0x0a51⟩,
   ⟨16, true, 32705, [], 0x0950⟩,
   ⟨16, true, 32709, [], 0x0b50⟩,
   ⟨16, true, 32707, [], 0x0b4f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at101p9l9batch0Ok : proved 101 644 9 9 at101p9l9batch0 := by
  apply History.verify_sound (p := prefix9p9u101) prefix9p9u101Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at101p9l9a17r32708 : Cell 101 644 9 9 17 false 32708 :=
  at101p9l9batch0Ok.1

theorem at101p9l9m17r32708 : Cell 101 644 9 9 17 true 32708 :=
  at101p9l9batch0Ok.2.1

theorem at101p9l9m17r32706 : Cell 101 644 9 9 17 true 32706 :=
  at101p9l9batch0Ok.2.2.1

theorem at101p9l9m17r32705 : Cell 101 644 9 9 17 true 32705 :=
  at101p9l9batch0Ok.2.2.2.1

theorem at101p9l9m17r32709 : Cell 101 644 9 9 17 true 32709 :=
  at101p9l9batch0Ok.2.2.2.2.1

theorem at101p9l9m17r32707 : Cell 101 644 9 9 17 true 32707 :=
  at101p9l9batch0Ok.2.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
