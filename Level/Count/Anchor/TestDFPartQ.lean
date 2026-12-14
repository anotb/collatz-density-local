module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixQ
public import Level.Count.Anchor.TestDFPartP

/-! # The unmarked estimate at binary skip 109 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at109p5l10batch0 : List Branch :=
  [⟨8, false, 0, [], 0x0b520b5100000b510b5200000000⟩,
   ⟨9, false, 64, [], 0x0b520b520000⟩,
   ⟨11, false, 704, [], 0x0c53⟩,
   ⟨11, false, 448, [], 0x0c53⟩,
   ⟨11, false, 960, [(17, 32704)], 0x000111550000105400000f5200000e5400000d530000⟩,
   ⟨8, false, 96, [], 0x0a510a520000⟩,
   ⟨6, false, 16, [], 0x0a520b500b52000000000a520a51000000000b520b5200000a5100000a510b520b500000000000000000⟩,
   ⟨6, false, 8, [], 0x0a500a5200000a520a51000000000c530c5100000b5200000b4e0b4f000000000a520b530b510000000000000000⟩,
   ⟨6, false, 24, [], 0x0b520b5200000b520b51000000000b520c510c53000000000b520d4e0d4f00000c5300000000000000000b510b5200000a5100000b4e0b5200000a52000000000000⟩,
   ⟨10, false, 452, [], 0x0c500c4e0000⟩,
   ⟨7, false, 36, [], 0x0a510a5200000a520b4e0b52000000000000⟩,
   ⟨9, false, 212, [], 0x0b520b500000⟩,
   ⟨9, false, 180, [], 0x0b510b520000⟩,
   ⟨9, false, 116, [], 0x0b500b520000⟩,
   ⟨7, false, 12, [], 0x0c520c5300000c500c53000000000a5200000a510a5100000000⟩,
   ⟨9, false, 108, [], 0x0a52⟩,
   ⟨7, false, 28, [], 0x0a520a5100000a520c4e0c4e00000b4e000000000000⟩,
   ⟨10, false, 444, [], 0x0d550f5400000e5400000d5300000c520000⟩,
   ⟨10, false, 124, [], 0x0b50⟩,
   ⟨7, false, 2, [], 0x0d540d4e00000c5200000b5200000b520b50000000000b520b5100000b520c530c510000000000000000⟩,
   ⟨10, false, 178, [], 0x0b52⟩,
   ⟨10, false, 370, [], 0x0b50⟩,
   ⟨7, false, 10, [], 0x0c530c5200000b5200000a5100000a500b510b52000000000000⟩,
   ⟨10, false, 298, [], 0x0b4e⟩,
   ⟨10, false, 106, [], 0x0b52⟩,
   ⟨7, false, 26, [], 0x0a520b520b4e000000000a510a5100000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p5l10batch0Ok : proved 109 644 5 10 at109p5l10batch0 := by
  apply History.verify_sound (p := prefix5p10u109) prefix5p10u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨⟨(Cell.halves (i := 5) (l := 10) at109p10l11a17r32704 at109p11l11a17r32704), True.intro⟩, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at109p5l10a9r0 : Cell 109 644 5 10 9 false 0 :=
  at109p5l10batch0Ok.1

theorem at109p5l10a10r64 : Cell 109 644 5 10 10 false 64 :=
  at109p5l10batch0Ok.2.1

theorem at109p5l10a12r704 : Cell 109 644 5 10 12 false 704 :=
  at109p5l10batch0Ok.2.2.1

theorem at109p5l10a12r448 : Cell 109 644 5 10 12 false 448 :=
  at109p5l10batch0Ok.2.2.2.1

theorem at109p5l10a12r960 : Cell 109 644 5 10 12 false 960 :=
  at109p5l10batch0Ok.2.2.2.2.1

theorem at109p5l10a9r96 : Cell 109 644 5 10 9 false 96 :=
  at109p5l10batch0Ok.2.2.2.2.2.1

theorem at109p5l10a7r16 : Cell 109 644 5 10 7 false 16 :=
  at109p5l10batch0Ok.2.2.2.2.2.2.1

theorem at109p5l10a7r8 : Cell 109 644 5 10 7 false 8 :=
  at109p5l10batch0Ok.2.2.2.2.2.2.2.1

theorem at109p5l10a7r24 : Cell 109 644 5 10 7 false 24 :=
  at109p5l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at109p5l10a11r452 : Cell 109 644 5 10 11 false 452 :=
  at109p5l10batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10a8r36 : Cell 109 644 5 10 8 false 36 :=
  at109p5l10batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10a10r212 : Cell 109 644 5 10 10 false 212 :=
  at109p5l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10a10r180 : Cell 109 644 5 10 10 false 180 :=
  at109p5l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10a10r116 : Cell 109 644 5 10 10 false 116 :=
  at109p5l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10a8r12 : Cell 109 644 5 10 8 false 12 :=
  at109p5l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10a10r108 : Cell 109 644 5 10 10 false 108 :=
  at109p5l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10a8r28 : Cell 109 644 5 10 8 false 28 :=
  at109p5l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10a11r444 : Cell 109 644 5 10 11 false 444 :=
  at109p5l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10a11r124 : Cell 109 644 5 10 11 false 124 :=
  at109p5l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10a8r2 : Cell 109 644 5 10 8 false 2 :=
  at109p5l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10a11r178 : Cell 109 644 5 10 11 false 178 :=
  at109p5l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10a11r370 : Cell 109 644 5 10 11 false 370 :=
  at109p5l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10a8r10 : Cell 109 644 5 10 8 false 10 :=
  at109p5l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10a11r298 : Cell 109 644 5 10 11 false 298 :=
  at109p5l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10a11r106 : Cell 109 644 5 10 11 false 106 :=
  at109p5l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10a8r26 : Cell 109 644 5 10 8 false 26 :=
  at109p5l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private def at109p5l10batch1 : List Branch :=
  [⟨10, false, 506, [], 0x0b53⟩,
   ⟨4, false, 6, [], 0x0b510b5200000a5200000d5611500000105500000f5500000e5400000d5300000c5300000b5200000b520b510000000000000a510a5200000a510b520c4e0c4e000000000000000000000a500a5200000a510a51000000000c530c5100000b5200000a5200000a520b520b51000000000000000000000b520b5200000b510b52000000000b500b5200000b510b520000000000000a520b4f0b4e000000000a510a520000000000000a520b510b52000000000a510a50000000000a520a5100000b500b5200000b520b52000000000000000000000000⟩,
   ⟨10, false, 65, [], 0x0b52⟩,
   ⟨16, false, 32705, [], 0x0d56⟩,
   ⟨7, false, 33, [], 0x0a520a5000000a510b520b51000000000000⟩,
   ⟨7, false, 17, [], 0x0c4e0c5300000b5200000a5100000a510b520b52000000000000⟩,
   ⟨11, false, 177, [], 0x0c4e⟩,
   ⟨10, false, 393, [], 0x0b4e⟩,
   ⟨7, false, 41, [], 0x0a510a5100000a4f0a5200000000⟩,
   ⟨9, false, 25, [], 0x0a50⟩,
   ⟨9, false, 217, [], 0x0b510b520000⟩,
   ⟨9, false, 57, [], 0x0b520c530c5000000000⟩,
   ⟨4, false, 5, [(17, 32701)], 0x0b500b5200000b520b510000000000010c560000105500000f5500000e5200000d5300000c5300000b5200000b510b520000000000000b520c4e0c4e000000000a5200000a510a520000000000000a520a5000000a510a52000000000c530c5100000b5200000a5000000a520b510b52000000000000000000000b520b5200000b520b51000000000b510b5200000b4f0b520000000000000b520b5100000a5200000a520b520b4e00000000000000000a510b510b52000000000a500a52000000000b520b5200000a5100000a520b510b52000000000000000000000000⟩,
   ⟨6, false, 3, [], 0x0a500a5200000a510a52000000000c520c4e00000b5200000b510b52000000000b520b5100000b520d4e0e4f0e4e000000000c5300000000000000000000⟩,
   ⟨9, false, 179, [], 0x0a52⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p5l10batch1Ok : proved 109 644 5 10 at109p5l10batch1 := by
  apply History.verify_sound (p := prefix5p10u109) prefix5p10u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨⟨(Cell.halves (i := 5) (l := 10) at109p10l11a17r32701 at109p11l11a17r32701), True.intro⟩, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at109p5l10a11r506 : Cell 109 644 5 10 11 false 506 :=
  at109p5l10batch1Ok.1

theorem at109p5l10a5r6 : Cell 109 644 5 10 5 false 6 :=
  at109p5l10batch1Ok.2.1

theorem at109p5l10a11r65 : Cell 109 644 5 10 11 false 65 :=
  at109p5l10batch1Ok.2.2.1

theorem at109p5l10a17r32705 : Cell 109 644 5 10 17 false 32705 :=
  at109p5l10batch1Ok.2.2.2.1

theorem at109p5l10a8r33 : Cell 109 644 5 10 8 false 33 :=
  at109p5l10batch1Ok.2.2.2.2.1

theorem at109p5l10a8r17 : Cell 109 644 5 10 8 false 17 :=
  at109p5l10batch1Ok.2.2.2.2.2.1

theorem at109p5l10a12r177 : Cell 109 644 5 10 12 false 177 :=
  at109p5l10batch1Ok.2.2.2.2.2.2.1

theorem at109p5l10a11r393 : Cell 109 644 5 10 11 false 393 :=
  at109p5l10batch1Ok.2.2.2.2.2.2.2.1

theorem at109p5l10a8r41 : Cell 109 644 5 10 8 false 41 :=
  at109p5l10batch1Ok.2.2.2.2.2.2.2.2.1

theorem at109p5l10a10r25 : Cell 109 644 5 10 10 false 25 :=
  at109p5l10batch1Ok.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10a10r217 : Cell 109 644 5 10 10 false 217 :=
  at109p5l10batch1Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10a10r57 : Cell 109 644 5 10 10 false 57 :=
  at109p5l10batch1Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10a5r5 : Cell 109 644 5 10 5 false 5 :=
  at109p5l10batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10a7r3 : Cell 109 644 5 10 7 false 3 :=
  at109p5l10batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10a10r179 : Cell 109 644 5 10 10 false 179 :=
  at109p5l10batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private def at109p5l10batch2 : List Branch :=
  [⟨9, false, 243, [], 0x0b520b500000⟩,
   ⟨10, false, 203, [], 0x0c520c530000⟩,
   ⟨7, false, 43, [], 0x0b4e0b4e00000a5200000a510a5100000000⟩,
   ⟨10, false, 411, [], 0x0b4e⟩,
   ⟨10, false, 475, [], 0x0b4e⟩,
   ⟨7, false, 59, [], 0x0b500b5200000b520b51000000000c55105200000c5500000d5400000d5400000c5300000b5200000b510b52000000000000⟩,
   ⟨10, false, 263, [], 0x0c500c530000⟩,
   ⟨10, false, 199, [], 0x0b52⟩,
   ⟨7, false, 39, [], 0x0a520b520b51000000000a510a5000000000⟩,
   ⟨9, false, 215, [], 0x0a52⟩,
   ⟨9, false, 247, [], 0x0b520b500000⟩,
   ⟨10, false, 399, [], 0x0b4e⟩,
   ⟨10, false, 367, [], 0x0b4e⟩,
   ⟨10, false, 415, [], 0x0b4e⟩,
   ⟨10, false, 351, [], 0x0b52⟩,
   ⟨7, false, 63, [(17, 32703)], 0x0b520b5200000b4f0b5200000000000111550000105500000f5400000e5400000d5200000c5300000b5200000b520b51000000000000⟩,
   ⟨11, true, 128, [], 0x0c53⟩,
   ⟨11, true, 896, [], 0x0c51⟩,
   ⟨11, true, 576, [], 0x0c53⟩,
   ⟨12, true, 1472, [], 0x0d4e⟩,
   ⟨9, true, 160, [], 0x0b520b4e0000⟩,
   ⟨9, true, 96, [], 0x0a51⟩,
   ⟨6, true, 16, [], 0x0b4f0b5200000a5200000a520a51000000000b520b5100000a5000000a520b510b520000000000000000⟩,
   ⟨6, true, 8, [], 0x0a510a5200000a510a50000000000c530c5200000c500c53000000000a5200000b520b5100000b510b520000000000000000⟩,
   ⟨6, true, 24, [], 0x0b520b5200000c530d4e0d4f000000000b52000000000c530c5200000b5200000b510b520000000000000b520b5200000a5100000b4e0b5100000a50000000000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p5l10batch2Ok : proved 109 644 5 10 at109p5l10batch2 := by
  apply History.verify_sound (p := prefix5p10u109) prefix5p10u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨⟨(Cell.halves (i := 5) (l := 10) at109p10l11a17r32703 at109p11l11a17r32703), True.intro⟩, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at109p5l10a10r243 : Cell 109 644 5 10 10 false 243 :=
  at109p5l10batch2Ok.1

theorem at109p5l10a11r203 : Cell 109 644 5 10 11 false 203 :=
  at109p5l10batch2Ok.2.1

theorem at109p5l10a8r43 : Cell 109 644 5 10 8 false 43 :=
  at109p5l10batch2Ok.2.2.1

theorem at109p5l10a11r411 : Cell 109 644 5 10 11 false 411 :=
  at109p5l10batch2Ok.2.2.2.1

theorem at109p5l10a11r475 : Cell 109 644 5 10 11 false 475 :=
  at109p5l10batch2Ok.2.2.2.2.1

theorem at109p5l10a8r59 : Cell 109 644 5 10 8 false 59 :=
  at109p5l10batch2Ok.2.2.2.2.2.1

theorem at109p5l10a11r263 : Cell 109 644 5 10 11 false 263 :=
  at109p5l10batch2Ok.2.2.2.2.2.2.1

theorem at109p5l10a11r199 : Cell 109 644 5 10 11 false 199 :=
  at109p5l10batch2Ok.2.2.2.2.2.2.2.1

theorem at109p5l10a8r39 : Cell 109 644 5 10 8 false 39 :=
  at109p5l10batch2Ok.2.2.2.2.2.2.2.2.1

theorem at109p5l10a10r215 : Cell 109 644 5 10 10 false 215 :=
  at109p5l10batch2Ok.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10a10r247 : Cell 109 644 5 10 10 false 247 :=
  at109p5l10batch2Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10a11r399 : Cell 109 644 5 10 11 false 399 :=
  at109p5l10batch2Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10a11r367 : Cell 109 644 5 10 11 false 367 :=
  at109p5l10batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10a11r415 : Cell 109 644 5 10 11 false 415 :=
  at109p5l10batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10a11r351 : Cell 109 644 5 10 11 false 351 :=
  at109p5l10batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10a8r63 : Cell 109 644 5 10 8 false 63 :=
  at109p5l10batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10m12r128 : Cell 109 644 5 10 12 true 128 :=
  at109p5l10batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10m12r896 : Cell 109 644 5 10 12 true 896 :=
  at109p5l10batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10m12r576 : Cell 109 644 5 10 12 true 576 :=
  at109p5l10batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10m13r1472 : Cell 109 644 5 10 13 true 1472 :=
  at109p5l10batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10m10r160 : Cell 109 644 5 10 10 true 160 :=
  at109p5l10batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10m10r96 : Cell 109 644 5 10 10 true 96 :=
  at109p5l10batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10m7r16 : Cell 109 644 5 10 7 true 16 :=
  at109p5l10batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10m7r8 : Cell 109 644 5 10 7 true 8 :=
  at109p5l10batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10m7r24 : Cell 109 644 5 10 7 true 24 :=
  at109p5l10batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private def at109p5l10batch3 : List Branch :=
  [⟨4, true, 4, [(17, 32700)], 0x0b520b5000000b520b520000000000010d5600000d5600000f5400000e5400000d5200000c5300000b5200000b510b520000000000000b510b5200000b520b4f000000000a520a510000000000000a510a5100000a500a52000000000c510c5300000c530c52000000000b4e0b52000000000a510a5200000000000000000b520b5200000b520b51000000000b520b5200000a51000000000a520c4e0c4e00000b4e000000000b510b5200000b510b5200000000000000000a510a5200000b500b4e00000a51000000000c520c4e00000b5100000a5200000b520b5200000c500c5300000b52000000000000000000000000⟩,
   ⟨10, true, 386, [], 0x0b52⟩,
   ⟨16, true, 32706, [], 0x0e55⟩,
   ⟨7, true, 34, [], 0x0a510a5100000a520b500b53000000000000⟩,
   ⟨9, true, 18, [], 0x0b520b510000⟩,
   ⟨12, true, 466, [], 0x0d51⟩,
   ⟨9, true, 178, [], 0x0a52⟩,
   ⟨9, true, 242, [], 0x0b500b520000⟩,
   ⟨7, true, 10, [], 0x0c530c5200000c520c53000000000a5100000a520b520c4e0c4e0000000000000000⟩,
   ⟨9, true, 106, [], 0x0b520b500000⟩,
   ⟨7, true, 26, [], 0x0b520b5000000a5100000a520a5100000000⟩,
   ⟨9, true, 58, [], 0x0c530c5000000b520000⟩,
   ⟨16, true, 32698, [], 0x0c55⟩,
   ⟨9, true, 250, [], 0x0b520b510000⟩,
   ⟨4, true, 6, [(17, 32702)], 0x0b520b5000000b520b5100000000000111560000105500000f5500000e5400000d5200000c5300000b5100000b520b520000000000000a510a5200000b4e0b5000000a520000000000000a510a5200000a510a52000000000c520c5300000c4f0c53000000000a5200000a510b510b52000000000000000000000b510b5200000b520b51000000000b520b5200000b520b500000000000000a520a5100000b520c4f0c53000000000a510000000000000a520b520b50000000000a520a51000000000b520b5200000b520b51000000000b520b5100000b520d4e0d5300000c4e0000000000000000000000000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p5l10batch3Ok : proved 109 644 5 10 at109p5l10batch3 := by
  apply History.verify_sound (p := prefix5p10u109) prefix5p10u109Eq
  · decide +kernel
  · exact ⟨⟨(Cell.halves (i := 5) (l := 10) at109p10l11m17r32700 at109p11l11m17r32700), True.intro⟩, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨⟨(Cell.halves (i := 5) (l := 10) at109p10l11m17r32702 at109p11l11m17r32702), True.intro⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at109p5l10m5r4 : Cell 109 644 5 10 5 true 4 :=
  at109p5l10batch3Ok.1

theorem at109p5l10m11r386 : Cell 109 644 5 10 11 true 386 :=
  at109p5l10batch3Ok.2.1

theorem at109p5l10m17r32706 : Cell 109 644 5 10 17 true 32706 :=
  at109p5l10batch3Ok.2.2.1

theorem at109p5l10m8r34 : Cell 109 644 5 10 8 true 34 :=
  at109p5l10batch3Ok.2.2.2.1

theorem at109p5l10m10r18 : Cell 109 644 5 10 10 true 18 :=
  at109p5l10batch3Ok.2.2.2.2.1

theorem at109p5l10m13r466 : Cell 109 644 5 10 13 true 466 :=
  at109p5l10batch3Ok.2.2.2.2.2.1

theorem at109p5l10m10r178 : Cell 109 644 5 10 10 true 178 :=
  at109p5l10batch3Ok.2.2.2.2.2.2.1

theorem at109p5l10m10r242 : Cell 109 644 5 10 10 true 242 :=
  at109p5l10batch3Ok.2.2.2.2.2.2.2.1

theorem at109p5l10m8r10 : Cell 109 644 5 10 8 true 10 :=
  at109p5l10batch3Ok.2.2.2.2.2.2.2.2.1

theorem at109p5l10m10r106 : Cell 109 644 5 10 10 true 106 :=
  at109p5l10batch3Ok.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10m8r26 : Cell 109 644 5 10 8 true 26 :=
  at109p5l10batch3Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10m10r58 : Cell 109 644 5 10 10 true 58 :=
  at109p5l10batch3Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10m17r32698 : Cell 109 644 5 10 17 true 32698 :=
  at109p5l10batch3Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10m10r250 : Cell 109 644 5 10 10 true 250 :=
  at109p5l10batch3Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l10m5r6 : Cell 109 644 5 10 5 true 6 :=
  at109p5l10batch3Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private def at109p5l10batch4 : List Branch :=
  [⟨4, true, 1, [(17, 32705)], 0x0b520b5300000b520b51000000000d530d5300000d540e4e0f4e0f4e00000000000000000b5200000b520b520000000000000b520b5000000a5100000a520a510000000000000a510a5200000a510a50000000000c530c5200000c530c52000000000b500b52000000000a510b520b52000000000000000000000b510b5200000b520b50000000000a520a51000000000b520b5100000a5200000b4f0b5200000b520b5100000000000000000a520a5100000a510a5200000000000111560000104e00000f5400000e5300000d5300000c5200000c510c53000000000b510b52000000000b520b5200000b520c500c530000000000000000000000000000⟩,
   ⟨6, true, 5, [], 0x0a510a5200000a510a50000000000b520b5200000b4f0b52000000000b520b5100000b520c530c4e00000000000000000000⟩,
   ⟨6, true, 21, [], 0x0b520b5200000b510b52000000000b520c500c4e000000000a52000000000b500b5200000a5100000a520a51000000000000⟩,
   ⟨6, true, 13, [], 0x0b4e0b4f00000b520b51000000000a510a52000000000c520c5300000c520c53000000000a5100000a520b520b500000000000000000⟩,
   ⟨10, true, 29, [], 0x0b52⟩,
   ⟨10, true, 285, [], 0x0b51⟩,
   ⟨10, true, 349, [], 0x0b52⟩,
   ⟨10, true, 477, [], 0x0b51⟩,
   ⟨8, true, 61, [], 0x0e56115400000e5600000f5500000e5300000d5300000c5200000b5100000b520b5100000000⟩,
   ⟨8, true, 125, [], 0x0b520b5200000b500b5200000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p5l10batch4Ok : proved 109 644 5 10 at109p5l10batch4 := by
  apply History.verify_sound (p := prefix5p10u109) prefix5p10u109Eq
  · decide +kernel
  · exact ⟨⟨(Cell.halves (i := 5) (l := 10) at109p10l11m17r32705 at109p11l11m17r32705), True.intro⟩, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at109p5l10m5r1 : Cell 109 644 5 10 5 true 1 :=
  at109p5l10batch4Ok.1

theorem at109p5l10m7r5 : Cell 109 644 5 10 7 true 5 :=
  at109p5l10batch4Ok.2.1

theorem at109p5l10m7r21 : Cell 109 644 5 10 7 true 21 :=
  at109p5l10batch4Ok.2.2.1

theorem at109p5l10m7r13 : Cell 109 644 5 10 7 true 13 :=
  at109p5l10batch4Ok.2.2.2.1

theorem at109p5l10m11r29 : Cell 109 644 5 10 11 true 29 :=
  at109p5l10batch4Ok.2.2.2.2.1

theorem at109p5l10m11r285 : Cell 109 644 5 10 11 true 285 :=
  at109p5l10batch4Ok.2.2.2.2.2.1

theorem at109p5l10m11r349 : Cell 109 644 5 10 11 true 349 :=
  at109p5l10batch4Ok.2.2.2.2.2.2.1

theorem at109p5l10m11r477 : Cell 109 644 5 10 11 true 477 :=
  at109p5l10batch4Ok.2.2.2.2.2.2.2.1

theorem at109p5l10m9r61 : Cell 109 644 5 10 9 true 61 :=
  at109p5l10batch4Ok.2.2.2.2.2.2.2.2.1

theorem at109p5l10m9r125 : Cell 109 644 5 10 9 true 125 :=
  at109p5l10batch4Ok.2.2.2.2.2.2.2.2.2.1

private def at109p5l10batch5 : List Branch :=
  [⟨4, true, 3, [], 0x0a520c4e0c5300000b52000000000d55105300000d5500000e5400000d5300000c5200000b5200000b520b510000000000000b520b5100000a5200000b4e0b5200000a510000000000000a510a5200000a520a51000000000c510c5300000c530c52000000000a5100000b520b5000000b520b52000000000000000000000b510b5200000b520b50000000000a520a51000000000b510b5200000a5200000b520c4e0d4e0d4e0000000000000b520b5200000000000000000a510a5200000b500b4e00000a51000000000d530d4e00000c5200000b5100000b520b51000000000b500b5200000b520c530c520000000000000000000000000000⟩,
   ⟨6, true, 7, [], 0x0a510b510b52000000000b4e0b4e00000a52000000000c520c5300000b5200000b510b52000000000a520b520c510c4e00000000000000000000⟩,
   ⟨8, true, 23, [], 0x0b4e0c530c50000000000a510000⟩,
   ⟨10, true, 343, [], 0x0b51⟩,
   ⟨8, true, 55, [], 0x0c520c5300000c530c50000000000b510b5200000000⟩,
   ⟨8, true, 119, [], 0x0b510b5200000b520b5200000000⟩,
   ⟨6, true, 15, [], 0x0a520b520b51000000000a520a50000000000c510c5300000b5200000a5200000b520b5100000b530b520000000000000000⟩,
   ⟨6, true, 31, [(17, 32703)], 0x0b520b5200000b520b5100000000000111560000105500000f5400000e5400000d5300000c5100000b5200000c4f0c5300000b520000000000000a510a5200000a520b500b520000000000000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p5l10batch5Ok : proved 109 644 5 10 at109p5l10batch5 := by
  apply History.verify_sound (p := prefix5p10u109) prefix5p10u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨⟨(Cell.halves (i := 5) (l := 10) at109p10l11m17r32703 at109p11l11m17r32703), True.intro⟩, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at109p5l10m5r3 : Cell 109 644 5 10 5 true 3 :=
  at109p5l10batch5Ok.1

theorem at109p5l10m7r7 : Cell 109 644 5 10 7 true 7 :=
  at109p5l10batch5Ok.2.1

theorem at109p5l10m9r23 : Cell 109 644 5 10 9 true 23 :=
  at109p5l10batch5Ok.2.2.1

theorem at109p5l10m11r343 : Cell 109 644 5 10 11 true 343 :=
  at109p5l10batch5Ok.2.2.2.1

theorem at109p5l10m9r55 : Cell 109 644 5 10 9 true 55 :=
  at109p5l10batch5Ok.2.2.2.2.1

theorem at109p5l10m9r119 : Cell 109 644 5 10 9 true 119 :=
  at109p5l10batch5Ok.2.2.2.2.2.1

theorem at109p5l10m7r15 : Cell 109 644 5 10 7 true 15 :=
  at109p5l10batch5Ok.2.2.2.2.2.2.1

theorem at109p5l10m7r31 : Cell 109 644 5 10 7 true 31 :=
  at109p5l10batch5Ok.2.2.2.2.2.2.2.1

theorem at109p5l10m17r32704 : Cell 109 644 5 10 17 true 32704 :=
  (Cell.halves (i := 5) (l := 10) at109p10l11m17r32704 at109p11l11m17r32704)

end CollatzLocal.Narrow.TwinClaim
end
