module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixC
public import Level.Count.Anchor.TestCXPartC
public import Level.Count.Angles.PrefixW
public import Level.Count.Angles.PrefixAB
public import Level.Count.Angles.PrefixI

/-! # The unmarked estimate at binary skip 101 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at101p2l11batch0 : List Branch :=
  [⟨16, false, 32704, [], 0x0b50⟩,
   ⟨8, false, 48, [], 0x094c⟩,
   ⟨11, false, 516, [], 0x0c4b⟩,
   ⟨11, false, 836, [], 0x0c4b⟩,
   ⟨16, false, 32708, [], 0x0c51⟩,
   ⟨9, false, 164, [], 0x0a4b⟩,
   ⟨10, false, 180, [], 0x0b4b⟩,
   ⟨10, false, 60, [], 0x0b4e⟩,
   ⟨16, false, 32706, [], 0x0c51⟩,
   ⟨8, false, 34, [], 0x0a4b0a4b0000⟩,
   ⟨16, false, 32705, [], 0x0b52⟩,
   ⟨9, false, 225, [], 0x0a4b⟩,
   ⟨8, false, 5, [], 0x0a4d0b4b0b4c00000000⟩,
   ⟨16, false, 32709, [], 0x0c51⟩,
   ⟨10, false, 187, [], 0x0c4b0c4b0000⟩,
   ⟨11, false, 519, [], 0x0c4b⟩,
   ⟨12, false, 1471, [], 0x0d4b⟩,
   ⟨10, true, 128, [], 0x0b4b⟩,
   ⟨16, true, 32704, [], 0x0b52⟩,
   ⟨10, true, 96, [], 0x0b4b⟩,
   ⟨7, true, 24, [], 0x0a4c0a4b00000a4d0a4b00000000⟩,
   ⟨16, true, 32708, [], 0x0c52⟩,
   ⟨10, true, 396, [], 0x0b4b⟩,
   ⟨10, true, 380, [], 0x0b4e⟩,
   ⟨10, true, 66, [], 0x0b4b⟩,
   ⟨16, true, 32706, [], 0x0c51⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at101p2l11batch0Ok : proved 101 644 2 11 at101p2l11batch0 := by
  apply History.verify_sound (p := prefix2p11u101) prefix2p11u101Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at101p2l11a17r32704 : Cell 101 644 2 11 17 false 32704 :=
  at101p2l11batch0Ok.1

theorem at101p2l11a9r48 : Cell 101 644 2 11 9 false 48 :=
  at101p2l11batch0Ok.2.1

theorem at101p2l11a12r516 : Cell 101 644 2 11 12 false 516 :=
  at101p2l11batch0Ok.2.2.1

theorem at101p2l11a12r836 : Cell 101 644 2 11 12 false 836 :=
  at101p2l11batch0Ok.2.2.2.1

theorem at101p2l11a17r32708 : Cell 101 644 2 11 17 false 32708 :=
  at101p2l11batch0Ok.2.2.2.2.1

theorem at101p2l11a10r164 : Cell 101 644 2 11 10 false 164 :=
  at101p2l11batch0Ok.2.2.2.2.2.1

theorem at101p2l11a11r180 : Cell 101 644 2 11 11 false 180 :=
  at101p2l11batch0Ok.2.2.2.2.2.2.1

theorem at101p2l11a11r60 : Cell 101 644 2 11 11 false 60 :=
  at101p2l11batch0Ok.2.2.2.2.2.2.2.1

theorem at101p2l11a17r32706 : Cell 101 644 2 11 17 false 32706 :=
  at101p2l11batch0Ok.2.2.2.2.2.2.2.2.1

theorem at101p2l11a9r34 : Cell 101 644 2 11 9 false 34 :=
  at101p2l11batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at101p2l11a17r32705 : Cell 101 644 2 11 17 false 32705 :=
  at101p2l11batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at101p2l11a10r225 : Cell 101 644 2 11 10 false 225 :=
  at101p2l11batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p2l11a9r5 : Cell 101 644 2 11 9 false 5 :=
  at101p2l11batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p2l11a17r32709 : Cell 101 644 2 11 17 false 32709 :=
  at101p2l11batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p2l11a11r187 : Cell 101 644 2 11 11 false 187 :=
  at101p2l11batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p2l11a12r519 : Cell 101 644 2 11 12 false 519 :=
  at101p2l11batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p2l11a13r1471 : Cell 101 644 2 11 13 false 1471 :=
  at101p2l11batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p2l11m11r128 : Cell 101 644 2 11 11 true 128 :=
  at101p2l11batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p2l11m17r32704 : Cell 101 644 2 11 17 true 32704 :=
  at101p2l11batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p2l11m11r96 : Cell 101 644 2 11 11 true 96 :=
  at101p2l11batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p2l11m8r24 : Cell 101 644 2 11 8 true 24 :=
  at101p2l11batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p2l11m17r32708 : Cell 101 644 2 11 17 true 32708 :=
  at101p2l11batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p2l11m11r396 : Cell 101 644 2 11 11 true 396 :=
  at101p2l11batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p2l11m11r380 : Cell 101 644 2 11 11 true 380 :=
  at101p2l11batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p2l11m11r66 : Cell 101 644 2 11 11 true 66 :=
  at101p2l11batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p2l11m17r32706 : Cell 101 644 2 11 17 true 32706 :=
  at101p2l11batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private def at101p2l11batch1 : List Branch :=
  [⟨10, true, 210, [], 0x0b4e⟩,
   ⟨10, true, 498, [], 0x0b4b⟩,
   ⟨7, true, 10, [], 0x0b4b0b4b00000a4d00000a4c0b4d0b4e000000000000⟩,
   ⟨9, true, 154, [], 0x0a4d⟩,
   ⟨16, true, 32710, [], 0x0c4e⟩,
   ⟨16, true, 32702, [], 0x0e4e⟩,
   ⟨10, true, 1, [], 0x0b4b⟩,
   ⟨16, true, 32705, [], 0x0c51⟩,
   ⟨10, true, 241, [], 0x0b4b⟩,
   ⟨7, true, 25, [], 0x094d0a4d0a4b00000000⟩,
   ⟨10, true, 249, [], 0x0b4b⟩,
   ⟨16, true, 32709, [], 0x0c51⟩,
   ⟨11, true, 245, [], 0x0c4b⟩,
   ⟨11, true, 109, [], 0x0c4b⟩,
   ⟨8, true, 61, [], 0x0c4e0c4b00000b4d00000b4b0b4b00000000⟩,
   ⟨9, true, 67, [], 0x0a4d⟩,
   ⟨16, true, 32707, [], 0x0c52⟩,
   ⟨9, true, 115, [], 0x0b4b0b4b0000⟩,
   ⟨9, true, 11, [], 0x0c4b0c4b00000b4b0000⟩,
   ⟨9, true, 171, [], 0x0a4b⟩,
   ⟨11, true, 155, [], 0x0c4b⟩,
   ⟨10, true, 187, [], 0x0b4e⟩,
   ⟨11, true, 251, [], 0x0c4b⟩,
   ⟨7, true, 23, [], 0x0a4c0a4b00000a4d0a4d00000000⟩,
   ⟨9, true, 175, [], 0x0a4b⟩,
   ⟨12, true, 959, [], 0x0d4b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at101p2l11batch1Ok : proved 101 644 2 11 at101p2l11batch1 := by
  apply History.verify_sound (p := prefix2p11u101) prefix2p11u101Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at101p2l11m11r210 : Cell 101 644 2 11 11 true 210 :=
  at101p2l11batch1Ok.1

theorem at101p2l11m11r498 : Cell 101 644 2 11 11 true 498 :=
  at101p2l11batch1Ok.2.1

theorem at101p2l11m8r10 : Cell 101 644 2 11 8 true 10 :=
  at101p2l11batch1Ok.2.2.1

theorem at101p2l11m10r154 : Cell 101 644 2 11 10 true 154 :=
  at101p2l11batch1Ok.2.2.2.1

theorem at101p2l11m17r32710 : Cell 101 644 2 11 17 true 32710 :=
  at101p2l11batch1Ok.2.2.2.2.1

theorem at101p2l11m17r32702 : Cell 101 644 2 11 17 true 32702 :=
  at101p2l11batch1Ok.2.2.2.2.2.1

theorem at101p2l11m11r1 : Cell 101 644 2 11 11 true 1 :=
  at101p2l11batch1Ok.2.2.2.2.2.2.1

theorem at101p2l11m17r32705 : Cell 101 644 2 11 17 true 32705 :=
  at101p2l11batch1Ok.2.2.2.2.2.2.2.1

theorem at101p2l11m11r241 : Cell 101 644 2 11 11 true 241 :=
  at101p2l11batch1Ok.2.2.2.2.2.2.2.2.1

theorem at101p2l11m8r25 : Cell 101 644 2 11 8 true 25 :=
  at101p2l11batch1Ok.2.2.2.2.2.2.2.2.2.1

theorem at101p2l11m11r249 : Cell 101 644 2 11 11 true 249 :=
  at101p2l11batch1Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at101p2l11m17r32709 : Cell 101 644 2 11 17 true 32709 :=
  at101p2l11batch1Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p2l11m12r245 : Cell 101 644 2 11 12 true 245 :=
  at101p2l11batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p2l11m12r109 : Cell 101 644 2 11 12 true 109 :=
  at101p2l11batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p2l11m9r61 : Cell 101 644 2 11 9 true 61 :=
  at101p2l11batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p2l11m10r67 : Cell 101 644 2 11 10 true 67 :=
  at101p2l11batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p2l11m17r32707 : Cell 101 644 2 11 17 true 32707 :=
  at101p2l11batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p2l11m10r115 : Cell 101 644 2 11 10 true 115 :=
  at101p2l11batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p2l11m10r11 : Cell 101 644 2 11 10 true 11 :=
  at101p2l11batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p2l11m10r171 : Cell 101 644 2 11 10 true 171 :=
  at101p2l11batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p2l11m12r155 : Cell 101 644 2 11 12 true 155 :=
  at101p2l11batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p2l11m11r187 : Cell 101 644 2 11 11 true 187 :=
  at101p2l11batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p2l11m12r251 : Cell 101 644 2 11 12 true 251 :=
  at101p2l11batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p2l11m8r23 : Cell 101 644 2 11 8 true 23 :=
  at101p2l11batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p2l11m10r175 : Cell 101 644 2 11 10 true 175 :=
  at101p2l11batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p2l11m13r959 : Cell 101 644 2 11 13 true 959 :=
  at101p2l11batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private def at101p2l11batch2 : List Branch :=
  [⟨16, true, 32703, [], 0x0b50⟩,
   ⟨9, true, 127, [], 0x0a4d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at101p2l11batch2Ok : proved 101 644 2 11 at101p2l11batch2 := by
  apply History.verify_sound (p := prefix2p11u101) prefix2p11u101Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at101p2l11m17r32703 : Cell 101 644 2 11 17 true 32703 :=
  at101p2l11batch2Ok.1

theorem at101p2l11m10r127 : Cell 101 644 2 11 10 true 127 :=
  at101p2l11batch2Ok.2.1

theorem at101p2l11a17r32707 : Cell 101 644 2 11 17 false 32707 :=
  (Cell.halves (i := 2) (l := 11) at101p4l12a17r32707 at101p5l12a17r32707)

private def at101p6l12batch0 : List Branch :=
  [⟨16, true, 32706, [], 0x0a52⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at101p6l12batch0Ok : proved 101 644 6 12 at101p6l12batch0 := by
  apply History.verify_sound (p := prefix6p12u101) prefix6p12u101Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at101p6l12m17r32706 : Cell 101 644 6 12 17 true 32706 :=
  at101p6l12batch0Ok.1

private def at101p7l12batch0 : List Branch :=
  [⟨16, true, 32706, [], 0x0b4f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at101p7l12batch0Ok : proved 101 644 7 12 at101p7l12batch0 := by
  apply History.verify_sound (p := prefix7p12u101) prefix7p12u101Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at101p7l12m17r32706 : Cell 101 644 7 12 17 true 32706 :=
  at101p7l12batch0Ok.1

private def at101p3l11batch0 : List Branch :=
  [⟨16, false, 32704, [], 0x0a52⟩,
   ⟨8, false, 48, [], 0x0a4a0a4a0000⟩,
   ⟨11, false, 516, [], 0x0c4a⟩,
   ⟨11, false, 836, [], 0x0c4a⟩,
   ⟨16, false, 32708, [], 0x0b52⟩,
   ⟨9, false, 164, [], 0x0a4a⟩,
   ⟨10, false, 180, [], 0x0b4a⟩,
   ⟨10, false, 60, [], 0x0b4b⟩,
   ⟨16, false, 32706, [], 0x0b52⟩,
   ⟨8, false, 34, [], 0x0a4a0b4a0b4a00000000⟩,
   ⟨16, false, 32705, [], 0x0b50⟩,
   ⟨9, false, 225, [], 0x0a4a⟩,
   ⟨8, false, 5, [], 0x0b4a0c4a0c4a000000000a4d0000⟩,
   ⟨16, false, 32709, [], 0x0b50⟩,
   ⟨16, false, 32707, [], 0x0b52⟩,
   ⟨10, false, 187, [], 0x0b4e⟩,
   ⟨11, false, 519, [], 0x0c4b⟩,
   ⟨12, false, 1471, [], 0x0d4a⟩,
   ⟨10, true, 128, [], 0x0b4e⟩,
   ⟨16, true, 32704, [], 0x0a51⟩,
   ⟨10, true, 96, [], 0x0b4a⟩,
   ⟨7, true, 24, [], 0x0a4d0a4a00000a4d0a4d00000000⟩,
   ⟨16, true, 32708, [], 0x0c51⟩,
   ⟨10, true, 396, [], 0x0b4a⟩,
   ⟨10, true, 380, [], 0x0b4b⟩,
   ⟨10, true, 66, [], 0x0b4b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at101p3l11batch0Ok : proved 101 644 3 11 at101p3l11batch0 := by
  apply History.verify_sound (p := prefix3p11u101) prefix3p11u101Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at101p3l11a17r32704 : Cell 101 644 3 11 17 false 32704 :=
  at101p3l11batch0Ok.1

theorem at101p3l11a9r48 : Cell 101 644 3 11 9 false 48 :=
  at101p3l11batch0Ok.2.1

theorem at101p3l11a12r516 : Cell 101 644 3 11 12 false 516 :=
  at101p3l11batch0Ok.2.2.1

theorem at101p3l11a12r836 : Cell 101 644 3 11 12 false 836 :=
  at101p3l11batch0Ok.2.2.2.1

theorem at101p3l11a17r32708 : Cell 101 644 3 11 17 false 32708 :=
  at101p3l11batch0Ok.2.2.2.2.1

theorem at101p3l11a10r164 : Cell 101 644 3 11 10 false 164 :=
  at101p3l11batch0Ok.2.2.2.2.2.1

theorem at101p3l11a11r180 : Cell 101 644 3 11 11 false 180 :=
  at101p3l11batch0Ok.2.2.2.2.2.2.1

theorem at101p3l11a11r60 : Cell 101 644 3 11 11 false 60 :=
  at101p3l11batch0Ok.2.2.2.2.2.2.2.1

theorem at101p3l11a17r32706 : Cell 101 644 3 11 17 false 32706 :=
  at101p3l11batch0Ok.2.2.2.2.2.2.2.2.1

theorem at101p3l11a9r34 : Cell 101 644 3 11 9 false 34 :=
  at101p3l11batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at101p3l11a17r32705 : Cell 101 644 3 11 17 false 32705 :=
  at101p3l11batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at101p3l11a10r225 : Cell 101 644 3 11 10 false 225 :=
  at101p3l11batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p3l11a9r5 : Cell 101 644 3 11 9 false 5 :=
  at101p3l11batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p3l11a17r32709 : Cell 101 644 3 11 17 false 32709 :=
  at101p3l11batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p3l11a17r32707 : Cell 101 644 3 11 17 false 32707 :=
  at101p3l11batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p3l11a11r187 : Cell 101 644 3 11 11 false 187 :=
  at101p3l11batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p3l11a12r519 : Cell 101 644 3 11 12 false 519 :=
  at101p3l11batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p3l11a13r1471 : Cell 101 644 3 11 13 false 1471 :=
  at101p3l11batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p3l11m11r128 : Cell 101 644 3 11 11 true 128 :=
  at101p3l11batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p3l11m17r32704 : Cell 101 644 3 11 17 true 32704 :=
  at101p3l11batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p3l11m11r96 : Cell 101 644 3 11 11 true 96 :=
  at101p3l11batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p3l11m8r24 : Cell 101 644 3 11 8 true 24 :=
  at101p3l11batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p3l11m17r32708 : Cell 101 644 3 11 17 true 32708 :=
  at101p3l11batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p3l11m11r396 : Cell 101 644 3 11 11 true 396 :=
  at101p3l11batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p3l11m11r380 : Cell 101 644 3 11 11 true 380 :=
  at101p3l11batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p3l11m11r66 : Cell 101 644 3 11 11 true 66 :=
  at101p3l11batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private def at101p3l11batch1 : List Branch :=
  [⟨10, true, 210, [], 0x0b4b⟩,
   ⟨10, true, 498, [], 0x0b4a⟩,
   ⟨7, true, 10, [], 0x0a4d0a4d00000a4d0b4e0c4a0c4a0000000000000000⟩,
   ⟨9, true, 154, [], 0x0a4b⟩,
   ⟨16, true, 32710, [], 0x0b51⟩,
   ⟨16, true, 32702, [], 0x0a51⟩,
   ⟨10, true, 1, [], 0x0b4d⟩,
   ⟨16, true, 32705, [], 0x0b52⟩,
   ⟨10, true, 241, [], 0x0b4a⟩,
   ⟨7, true, 25, [], 0x0a4c0a4a00000b4a0b4a00000a4a00000000⟩,
   ⟨10, true, 249, [], 0x0b4a⟩,
   ⟨16, true, 32709, [], 0x0c51⟩,
   ⟨11, true, 245, [], 0x0c4a⟩,
   ⟨11, true, 109, [], 0x0c4a⟩,
   ⟨8, true, 61, [], 0x0c4f0d4a0d4a000000000b4e00000a4d0000⟩,
   ⟨9, true, 67, [], 0x0b4b0b4e0000⟩,
   ⟨16, true, 32707, [], 0x0c51⟩,
   ⟨9, true, 115, [], 0x0a4d⟩,
   ⟨9, true, 11, [], 0x0a4d⟩,
   ⟨9, true, 171, [], 0x0a4a⟩,
   ⟨11, true, 155, [], 0x0c4a⟩,
   ⟨10, true, 187, [], 0x0b4c⟩,
   ⟨11, true, 251, [], 0x0c4a⟩,
   ⟨7, true, 23, [], 0x094d0b4a0b4a00000a4d00000000⟩,
   ⟨9, true, 175, [], 0x0a4a⟩,
   ⟨12, true, 959, [], 0x0d4f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at101p3l11batch1Ok : proved 101 644 3 11 at101p3l11batch1 := by
  apply History.verify_sound (p := prefix3p11u101) prefix3p11u101Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at101p3l11m11r210 : Cell 101 644 3 11 11 true 210 :=
  at101p3l11batch1Ok.1

theorem at101p3l11m11r498 : Cell 101 644 3 11 11 true 498 :=
  at101p3l11batch1Ok.2.1

theorem at101p3l11m8r10 : Cell 101 644 3 11 8 true 10 :=
  at101p3l11batch1Ok.2.2.1

theorem at101p3l11m10r154 : Cell 101 644 3 11 10 true 154 :=
  at101p3l11batch1Ok.2.2.2.1

theorem at101p3l11m17r32710 : Cell 101 644 3 11 17 true 32710 :=
  at101p3l11batch1Ok.2.2.2.2.1

theorem at101p3l11m17r32702 : Cell 101 644 3 11 17 true 32702 :=
  at101p3l11batch1Ok.2.2.2.2.2.1

theorem at101p3l11m11r1 : Cell 101 644 3 11 11 true 1 :=
  at101p3l11batch1Ok.2.2.2.2.2.2.1

theorem at101p3l11m17r32705 : Cell 101 644 3 11 17 true 32705 :=
  at101p3l11batch1Ok.2.2.2.2.2.2.2.1

theorem at101p3l11m11r241 : Cell 101 644 3 11 11 true 241 :=
  at101p3l11batch1Ok.2.2.2.2.2.2.2.2.1

theorem at101p3l11m8r25 : Cell 101 644 3 11 8 true 25 :=
  at101p3l11batch1Ok.2.2.2.2.2.2.2.2.2.1

theorem at101p3l11m11r249 : Cell 101 644 3 11 11 true 249 :=
  at101p3l11batch1Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at101p3l11m17r32709 : Cell 101 644 3 11 17 true 32709 :=
  at101p3l11batch1Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p3l11m12r245 : Cell 101 644 3 11 12 true 245 :=
  at101p3l11batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p3l11m12r109 : Cell 101 644 3 11 12 true 109 :=
  at101p3l11batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p3l11m9r61 : Cell 101 644 3 11 9 true 61 :=
  at101p3l11batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p3l11m10r67 : Cell 101 644 3 11 10 true 67 :=
  at101p3l11batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p3l11m17r32707 : Cell 101 644 3 11 17 true 32707 :=
  at101p3l11batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p3l11m10r115 : Cell 101 644 3 11 10 true 115 :=
  at101p3l11batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p3l11m10r11 : Cell 101 644 3 11 10 true 11 :=
  at101p3l11batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p3l11m10r171 : Cell 101 644 3 11 10 true 171 :=
  at101p3l11batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p3l11m12r155 : Cell 101 644 3 11 12 true 155 :=
  at101p3l11batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p3l11m11r187 : Cell 101 644 3 11 11 true 187 :=
  at101p3l11batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p3l11m12r251 : Cell 101 644 3 11 12 true 251 :=
  at101p3l11batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p3l11m8r23 : Cell 101 644 3 11 8 true 23 :=
  at101p3l11batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p3l11m10r175 : Cell 101 644 3 11 10 true 175 :=
  at101p3l11batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p3l11m13r959 : Cell 101 644 3 11 13 true 959 :=
  at101p3l11batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private def at101p3l11batch2 : List Branch :=
  [⟨16, true, 32703, [], 0x0a51⟩,
   ⟨9, true, 127, [], 0x0a4b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at101p3l11batch2Ok : proved 101 644 3 11 at101p3l11batch2 := by
  apply History.verify_sound (p := prefix3p11u101) prefix3p11u101Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at101p3l11m17r32703 : Cell 101 644 3 11 17 true 32703 :=
  at101p3l11batch2Ok.1

theorem at101p3l11m10r127 : Cell 101 644 3 11 10 true 127 :=
  at101p3l11batch2Ok.2.1

theorem at101p3l11m17r32706 : Cell 101 644 3 11 17 true 32706 :=
  (Cell.halves (i := 3) (l := 11) at101p6l12m17r32706 at101p7l12m17r32706)

end CollatzLocal.Narrow.TwinClaim
end
