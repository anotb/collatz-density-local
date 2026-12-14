module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixU

/-! # The unmarked estimate at binary skip 101 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at101p6l9batch0 : List Branch :=
  [⟨10, false, 0, [], 0x0b49⟩,
   ⟨7, false, 32, [], 0x094b094a0000⟩,
   ⟨7, false, 16, [], 0x0b4d0c490c49000000000a490000094b0000⟩,
   ⟨7, false, 8, [], 0x0a4b0a4900000b490b4900000a4c00000000⟩,
   ⟨10, false, 184, [], 0x0b49⟩,
   ⟨10, false, 452, [], 0x0c4d0c490000⟩,
   ⟨9, false, 100, [], 0x0a49⟩,
   ⟨7, false, 20, [], 0x0a4c0a490000094c0000⟩,
   ⟨9, false, 44, [], 0x0a49⟩,
   ⟨6, false, 28, [], 0x0a4a0a4c00000a4b0a4c000000000a4b0a490000094c00000000⟩,
   ⟨10, false, 450, [], 0x0c4e0e4900000d4900000c4d0000⟩,
   ⟨7, false, 34, [], 0x094b094b0000⟩,
   ⟨7, false, 18, [], 0x0b4d0b4c00000a4900000a490b490b49000000000000⟩,
   ⟨9, false, 114, [], 0x0a49⟩,
   ⟨9, false, 186, [], 0x0a4a⟩,
   ⟨9, false, 122, [], 0x0a4c⟩,
   ⟨8, false, 6, [], 0x0a4c0b490b4a00000000⟩,
   ⟨9, false, 70, [], 0x0a4b⟩,
   ⟨16, false, 32710, [], 0x0b4f⟩,
   ⟨8, false, 102, [], 0x094a⟩,
   ⟨6, false, 22, [], 0x094b0a490a49000000000a4b0a4900000a490a4c000000000000⟩,
   ⟨9, false, 142, [], 0x0a49⟩,
   ⟨9, false, 238, [], 0x0a49⟩,
   ⟨6, false, 30, [], 0x0a4b0a4c00000b4b0b4c00000a4c000000000a4a0a490000094b00000000⟩,
   ⟨6, false, 1, [], 0x094b094b00000c4d0d490d49000000000b4900000a4c00000a4c0a4b000000000000⟩,
   ⟨6, false, 17, [], 0x094b094a00000b4c0b4a00000a490000094b00000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at101p6l9batch0Ok : proved 101 644 6 9 at101p6l9batch0 := by
  apply History.verify_sound (p := prefix6p9u101) prefix6p9u101Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at101p6l9a11r0 : Cell 101 644 6 9 11 false 0 :=
  at101p6l9batch0Ok.1

theorem at101p6l9a8r32 : Cell 101 644 6 9 8 false 32 :=
  at101p6l9batch0Ok.2.1

theorem at101p6l9a8r16 : Cell 101 644 6 9 8 false 16 :=
  at101p6l9batch0Ok.2.2.1

theorem at101p6l9a8r8 : Cell 101 644 6 9 8 false 8 :=
  at101p6l9batch0Ok.2.2.2.1

theorem at101p6l9a11r184 : Cell 101 644 6 9 11 false 184 :=
  at101p6l9batch0Ok.2.2.2.2.1

theorem at101p6l9a11r452 : Cell 101 644 6 9 11 false 452 :=
  at101p6l9batch0Ok.2.2.2.2.2.1

theorem at101p6l9a10r100 : Cell 101 644 6 9 10 false 100 :=
  at101p6l9batch0Ok.2.2.2.2.2.2.1

theorem at101p6l9a8r20 : Cell 101 644 6 9 8 false 20 :=
  at101p6l9batch0Ok.2.2.2.2.2.2.2.1

theorem at101p6l9a10r44 : Cell 101 644 6 9 10 false 44 :=
  at101p6l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at101p6l9a7r28 : Cell 101 644 6 9 7 false 28 :=
  at101p6l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9a11r450 : Cell 101 644 6 9 11 false 450 :=
  at101p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9a8r34 : Cell 101 644 6 9 8 false 34 :=
  at101p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9a8r18 : Cell 101 644 6 9 8 false 18 :=
  at101p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9a10r114 : Cell 101 644 6 9 10 false 114 :=
  at101p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9a10r186 : Cell 101 644 6 9 10 false 186 :=
  at101p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9a10r122 : Cell 101 644 6 9 10 false 122 :=
  at101p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9a9r6 : Cell 101 644 6 9 9 false 6 :=
  at101p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9a10r70 : Cell 101 644 6 9 10 false 70 :=
  at101p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9a17r32710 : Cell 101 644 6 9 17 false 32710 :=
  at101p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9a9r102 : Cell 101 644 6 9 9 false 102 :=
  at101p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9a7r22 : Cell 101 644 6 9 7 false 22 :=
  at101p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9a10r142 : Cell 101 644 6 9 10 false 142 :=
  at101p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9a10r238 : Cell 101 644 6 9 10 false 238 :=
  at101p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9a7r30 : Cell 101 644 6 9 7 false 30 :=
  at101p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9a7r1 : Cell 101 644 6 9 7 false 1 :=
  at101p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9a7r17 : Cell 101 644 6 9 7 false 17 :=
  at101p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private def at101p6l9batch1 : List Branch :=
  [⟨9, false, 201, [], 0x0a49⟩,
   ⟨9, false, 185, [], 0x0a4a⟩,
   ⟨7, false, 5, [], 0x0c4d0c4900000b4900000a4c00000a4c0a4b00000000⟩,
   ⟨6, false, 13, [], 0x0a490a490000094900000b4c0b4a00000a4900000a490a4c000000000000⟩,
   ⟨8, false, 93, [], 0x0a4a0a490000⟩,
   ⟨9, false, 253, [], 0x0a4c⟩,
   ⟨4, false, 3, [], 0x0a4a0a4c00000a4c0a4b00000000094b094b00000000094a094b00000a4b0a4900000a490a4c0000000000000000094b0a490a49000000000b4c0b4b00000a4900000a490a4c000000000000094b094a00000b4f0f4900000e4900000d4900000c4900000b4900000a4c0000094b0000000000000000⟩,
   ⟨9, false, 71, [], 0x0a4a⟩,
   ⟨7, false, 39, [], 0x094b0a490a4900000000⟩,
   ⟨7, false, 23, [], 0x094b0a490a4b00000000⟩,
   ⟨10, false, 183, [], 0x0b49⟩,
   ⟨6, false, 15, [], 0x094a094900000b4d0b4b00000a490000094b00000000⟩,
   ⟨9, false, 31, [], 0x0a49⟩,
   ⟨6, true, 0, [], 0x094b0a490a49000000000d4e0d4900000c4b00000b4d00000a4c00000a4c0a4c000000000000⟩,
   ⟨9, true, 208, [], 0x0b4d0c490c4a00000000⟩,
   ⟨9, true, 112, [], 0x0a49⟩,
   ⟨6, true, 8, [], 0x0a490a490000094b00000b4b0b4900000a4c00000a4c0a4c000000000000⟩,
   ⟨9, true, 184, [], 0x0a4a⟩,
   ⟨9, true, 4, [], 0x0a4c⟩,
   ⟨16, true, 32708, [], 0x0c50⟩,
   ⟨6, true, 20, [], 0x0a490a4b00000a490a49000000000b4d0b4900000a4900000a4a0a4c000000000000⟩,
   ⟨8, true, 76, [], 0x0b4d0b4a00000a490000⟩,
   ⟨8, true, 108, [], 0x094b⟩,
   ⟨6, true, 28, [], 0x0a4a0a4c00000b4c0b4b00000a4c000000000a4b0a490000094b00000000⟩,
   ⟨4, true, 2, [], 0x0a4b0a4c00000a4c0a4c00000000094b0a4c0a490000000000000a490b490b4900000000094b00000a4c0a4900000a4b0a4c0000000000000000094c094b00000b4d0b4c00000a4900000a490a4a000000000000094b094b00000c4f104d00000c4f00000e4e00000d4e00000c4a00000b4d00000a4c00000a4c0a4c00000000000000000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at101p6l9batch1Ok : proved 101 644 6 9 at101p6l9batch1 := by
  apply History.verify_sound (p := prefix6p9u101) prefix6p9u101Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at101p6l9a10r201 : Cell 101 644 6 9 10 false 201 :=
  at101p6l9batch1Ok.1

theorem at101p6l9a10r185 : Cell 101 644 6 9 10 false 185 :=
  at101p6l9batch1Ok.2.1

theorem at101p6l9a8r5 : Cell 101 644 6 9 8 false 5 :=
  at101p6l9batch1Ok.2.2.1

theorem at101p6l9a7r13 : Cell 101 644 6 9 7 false 13 :=
  at101p6l9batch1Ok.2.2.2.1

theorem at101p6l9a9r93 : Cell 101 644 6 9 9 false 93 :=
  at101p6l9batch1Ok.2.2.2.2.1

theorem at101p6l9a10r253 : Cell 101 644 6 9 10 false 253 :=
  at101p6l9batch1Ok.2.2.2.2.2.1

theorem at101p6l9a5r3 : Cell 101 644 6 9 5 false 3 :=
  at101p6l9batch1Ok.2.2.2.2.2.2.1

theorem at101p6l9a10r71 : Cell 101 644 6 9 10 false 71 :=
  at101p6l9batch1Ok.2.2.2.2.2.2.2.1

theorem at101p6l9a8r39 : Cell 101 644 6 9 8 false 39 :=
  at101p6l9batch1Ok.2.2.2.2.2.2.2.2.1

theorem at101p6l9a8r23 : Cell 101 644 6 9 8 false 23 :=
  at101p6l9batch1Ok.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9a11r183 : Cell 101 644 6 9 11 false 183 :=
  at101p6l9batch1Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9a7r15 : Cell 101 644 6 9 7 false 15 :=
  at101p6l9batch1Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9a10r31 : Cell 101 644 6 9 10 false 31 :=
  at101p6l9batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9m7r0 : Cell 101 644 6 9 7 true 0 :=
  at101p6l9batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9m10r208 : Cell 101 644 6 9 10 true 208 :=
  at101p6l9batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9m10r112 : Cell 101 644 6 9 10 true 112 :=
  at101p6l9batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9m7r8 : Cell 101 644 6 9 7 true 8 :=
  at101p6l9batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9m10r184 : Cell 101 644 6 9 10 true 184 :=
  at101p6l9batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9m10r4 : Cell 101 644 6 9 10 true 4 :=
  at101p6l9batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9m17r32708 : Cell 101 644 6 9 17 true 32708 :=
  at101p6l9batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9m7r20 : Cell 101 644 6 9 7 true 20 :=
  at101p6l9batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9m9r76 : Cell 101 644 6 9 9 true 76 :=
  at101p6l9batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9m9r108 : Cell 101 644 6 9 9 true 108 :=
  at101p6l9batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9m7r28 : Cell 101 644 6 9 7 true 28 :=
  at101p6l9batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9m5r2 : Cell 101 644 6 9 5 true 2 :=
  at101p6l9batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private def at101p6l9batch2 : List Branch :=
  [⟨11, true, 454, [], 0x0c49⟩,
   ⟨16, true, 32710, [], 0x0c50⟩,
   ⟨8, true, 38, [], 0x0a490a4b0000⟩,
   ⟨8, true, 102, [], 0x094a⟩,
   ⟨9, true, 86, [], 0x0a49⟩,
   ⟨9, true, 182, [], 0x0a49⟩,
   ⟨6, true, 14, [], 0x094b094b00000b4d0b4c00000a4900000a490a4c000000000000⟩,
   ⟨6, true, 30, [], 0x0a4b0a4c00000b4d0b4c00000a4c000000000a490a490000094b00000000⟩,
   ⟨4, true, 1, [], 0x0a4c0a4b00000a4a0a4900000000094c0a4c0a49000000000000094b094b00000c490c4900000b4900000a4900000a4c0b490b4c00000000000000000000094b0a490a49000000000b4c0c490c49000000000a490000094b00000000094b094b00000d4e0d4a00000c4d00000b4d00000a4c00000a4c0a4c00000000000000000000⟩,
   ⟨6, true, 5, [], 0x094a0a4b0a4c000000000d4e0e4900000d4900000c4900000b4b00000a4c00000a4c0a4b000000000000⟩,
   ⟨6, true, 21, [], 0x0a490b490b4900000000094b00000a4c0a4900000a4c0a4b000000000000⟩,
   ⟨6, true, 13, [], 0x0a490a4c0000094b00000b4c0b4d00000a4c00000a490a4c000000000000⟩,
   ⟨9, true, 93, [], 0x0a49⟩,
   ⟨7, true, 61, [], 0x0a4c0a4b00000b4c0b4d00000a4b00000000⟩,
   ⟨8, true, 3, [], 0x0a4c0a4b0000⟩,
   ⟨8, true, 67, [], 0x0c4f0f4e00000c4f00000d4a00000c4d00000b4c00000a4c0000⟩,
   ⟨8, true, 19, [], 0x0a490a4c0000⟩,
   ⟨8, true, 51, [], 0x094a⟩,
   ⟨6, true, 11, [], 0x0a490a4a0000094b00000b4d0b4900000a4900000a4a0a4c000000000000⟩,
   ⟨6, true, 27, [], 0x0b490b4900000a4c00000a4c0a4c00000000094b094b00000000⟩,
   ⟨9, true, 7, [], 0x0a4c⟩,
   ⟨9, true, 39, [], 0x0a4a⟩,
   ⟨6, true, 23, [], 0x0a4c0a4b00000a4a0a4900000000094b0a4c0a4b000000000000⟩,
   ⟨6, true, 15, [], 0x0a490a490000094900000b4d0b4b00000a490000094c00000000⟩,
   ⟨9, true, 223, [], 0x0a49⟩,
   ⟨9, true, 255, [], 0x0a4a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at101p6l9batch2Ok : proved 101 644 6 9 at101p6l9batch2 := by
  apply History.verify_sound (p := prefix6p9u101) prefix6p9u101Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at101p6l9m12r454 : Cell 101 644 6 9 12 true 454 :=
  at101p6l9batch2Ok.1

theorem at101p6l9m17r32710 : Cell 101 644 6 9 17 true 32710 :=
  at101p6l9batch2Ok.2.1

theorem at101p6l9m9r38 : Cell 101 644 6 9 9 true 38 :=
  at101p6l9batch2Ok.2.2.1

theorem at101p6l9m9r102 : Cell 101 644 6 9 9 true 102 :=
  at101p6l9batch2Ok.2.2.2.1

theorem at101p6l9m10r86 : Cell 101 644 6 9 10 true 86 :=
  at101p6l9batch2Ok.2.2.2.2.1

theorem at101p6l9m10r182 : Cell 101 644 6 9 10 true 182 :=
  at101p6l9batch2Ok.2.2.2.2.2.1

theorem at101p6l9m7r14 : Cell 101 644 6 9 7 true 14 :=
  at101p6l9batch2Ok.2.2.2.2.2.2.1

theorem at101p6l9m7r30 : Cell 101 644 6 9 7 true 30 :=
  at101p6l9batch2Ok.2.2.2.2.2.2.2.1

theorem at101p6l9m5r1 : Cell 101 644 6 9 5 true 1 :=
  at101p6l9batch2Ok.2.2.2.2.2.2.2.2.1

theorem at101p6l9m7r5 : Cell 101 644 6 9 7 true 5 :=
  at101p6l9batch2Ok.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9m7r21 : Cell 101 644 6 9 7 true 21 :=
  at101p6l9batch2Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9m7r13 : Cell 101 644 6 9 7 true 13 :=
  at101p6l9batch2Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9m10r93 : Cell 101 644 6 9 10 true 93 :=
  at101p6l9batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9m8r61 : Cell 101 644 6 9 8 true 61 :=
  at101p6l9batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9m9r3 : Cell 101 644 6 9 9 true 3 :=
  at101p6l9batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9m9r67 : Cell 101 644 6 9 9 true 67 :=
  at101p6l9batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9m9r19 : Cell 101 644 6 9 9 true 19 :=
  at101p6l9batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9m9r51 : Cell 101 644 6 9 9 true 51 :=
  at101p6l9batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9m7r11 : Cell 101 644 6 9 7 true 11 :=
  at101p6l9batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9m7r27 : Cell 101 644 6 9 7 true 27 :=
  at101p6l9batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9m10r7 : Cell 101 644 6 9 10 true 7 :=
  at101p6l9batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9m10r39 : Cell 101 644 6 9 10 true 39 :=
  at101p6l9batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9m7r23 : Cell 101 644 6 9 7 true 23 :=
  at101p6l9batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9m7r15 : Cell 101 644 6 9 7 true 15 :=
  at101p6l9batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9m10r223 : Cell 101 644 6 9 10 true 223 :=
  at101p6l9batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p6l9m10r255 : Cell 101 644 6 9 10 true 255 :=
  at101p6l9batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
