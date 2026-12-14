module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAA
public import Level.Count.Angles.PrefixG
public import Level.Count.Anchor.TestETPartJ

/-! # The unmarked estimate at binary skip 149 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at149p7l10batch0 : List Branch :=
  [⟨17, false, 65448, [], 0x0d70⟩,
   ⟨17, false, 65452, [], 0x0e70⟩,
   ⟨17, false, 65450, [], 0x0e71156700001467000013670000⟩,
   ⟨17, false, 65446, [], 0x0c70⟩,
   ⟨17, false, 65449, [], 0x0e70⟩,
   ⟨17, false, 65453, [], 0x0e6d⟩,
   ⟨17, false, 65451, [], 0x0d72156700001467000013670000⟩,
   ⟨17, true, 65448, [], 0x0d72156e00000e7100000e700000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p7l10batch0Ok : proved 149 802 7 10 at149p7l10batch0 := by
  apply History.verify_sound (p := prefix7p10u149) prefix7p10u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at149p7l10a18r65448 : Cell 149 802 7 10 18 false 65448 :=
  at149p7l10batch0Ok.1

theorem at149p7l10a18r65452 : Cell 149 802 7 10 18 false 65452 :=
  at149p7l10batch0Ok.2.1

theorem at149p7l10a18r65450 : Cell 149 802 7 10 18 false 65450 :=
  at149p7l10batch0Ok.2.2.1

theorem at149p7l10a18r65446 : Cell 149 802 7 10 18 false 65446 :=
  at149p7l10batch0Ok.2.2.2.1

theorem at149p7l10a18r65449 : Cell 149 802 7 10 18 false 65449 :=
  at149p7l10batch0Ok.2.2.2.2.1

theorem at149p7l10a18r65453 : Cell 149 802 7 10 18 false 65453 :=
  at149p7l10batch0Ok.2.2.2.2.2.1

theorem at149p7l10a18r65451 : Cell 149 802 7 10 18 false 65451 :=
  at149p7l10batch0Ok.2.2.2.2.2.2.1

theorem at149p7l10m18r65448 : Cell 149 802 7 10 18 true 65448 :=
  at149p7l10batch0Ok.2.2.2.2.2.2.2.1

private def at149p7l10batch1 : List Branch :=
  [⟨17, true, 65452, [], 0x0e7113670000⟩,
   ⟨17, true, 65450, [], 0x0e73187100000e7300000e7200000e720000146e000013670000⟩,
   ⟨17, true, 65449, [], 0x0f7113700000⟩,
   ⟨17, true, 65453, [], 0x0e6f⟩,
   ⟨17, true, 65451, [], 0x0e72156700001467000013670000⟩,
   ⟨17, true, 65447, [], 0x0d70⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p7l10batch1Ok : proved 149 802 7 10 at149p7l10batch1 := by
  apply History.verify_sound (p := prefix7p10u149) prefix7p10u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at149p7l10m18r65452 : Cell 149 802 7 10 18 true 65452 :=
  at149p7l10batch1Ok.1

theorem at149p7l10m18r65450 : Cell 149 802 7 10 18 true 65450 :=
  at149p7l10batch1Ok.2.1

theorem at149p7l10m18r65449 : Cell 149 802 7 10 18 true 65449 :=
  at149p7l10batch1Ok.2.2.1

theorem at149p7l10m18r65453 : Cell 149 802 7 10 18 true 65453 :=
  at149p7l10batch1Ok.2.2.2.1

theorem at149p7l10m18r65451 : Cell 149 802 7 10 18 true 65451 :=
  at149p7l10batch1Ok.2.2.2.2.1

theorem at149p7l10m18r65447 : Cell 149 802 7 10 18 true 65447 :=
  at149p7l10batch1Ok.2.2.2.2.2.1

private def at149p3l9batch0 : List Branch :=
  [⟨6, false, 8, [(18, 65448)], 0x0c6b0c6b00000c6a0c6c000000000b6b0c6b0e670e6700000d6700000000000000000001126d0000116e0000106e00000f6d00000e6a00000d6c00000c6c00000c6b0c6b000000000c6b0c6c00000d670d6c00000c6b00000000000000000b6a0b6b00000c6c0c6900000b6b000000000b6b0b6a00000b6b0b6a0000000000000000⟩,
   ⟨6, false, 4, [], 0x0c690c6b00000b6b00000c6b0c6b00000c6a0c6c0000000000000d6d0e6b00000d6c00000d690d6c000000000c6b0c6c000000000c6a0c6c00000c6b0c6b00000000000000000b6b0d670d6700000c6c000000000b6b0b6a000000000b6a0c6b0c6c000000000b6b0b6a0000000000000000⟩,
   ⟨12, false, 1442, [], 0x0e670c6c0000⟩,
   ⟨11, false, 906, [], 0x0c67⟩,
   ⟨13, false, 2538, [], 0x0e67⟩,
   ⟨11, false, 90, [], 0x0c6b⟩,
   ⟨17, false, 65454, [], 0x0d6f⟩,
   ⟨11, false, 670, [], 0x0c6b⟩,
   ⟨12, false, 689, [], 0x0d68⟩,
   ⟨13, false, 873, [], 0x0d67⟩,
   ⟨6, false, 5, [], 0x0c6a0c6c00000b6b00000c6a0c6b00000c6b0c6c0000000000000d6f116900000d6e00000e6d00000e6d00000d6c00000c6c00000c6b0c6b000000000c6c0c6b00000c6b0c6a00000000000000000c6a0c6c00000c6b0c6b000000000c690c6b00000b6b000000000b6a0c6b0c6c000000000c6c0c6b00000c670c6700000000000000000000⟩,
   ⟨6, false, 19, [], 0x0c6c0d6c0d6b000000000c6b0c6a000000000b6b0b6a000000000c6b0c6b00000c690c6c000000000b6b0c6a0c6b00000000000000000b6a0b6b00000c690c6b00000b6b000000000b6a0b6b00000b6b0c670c6b00000000000000000000⟩,
   ⟨9, false, 135, [], 0x0b6a0b6b0000⟩,
   ⟨17, false, 65447, [], 0x0e6f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p3l9batch0Ok : proved 149 802 3 9 at149p3l9batch0 := by
  apply History.verify_sound (p := prefix3p9u149) prefix3p9u149Eq
  · decide +kernel
  · exact ⟨⟨(Cell.halves (i := 3) (l := 9) at149p6l10a18r65448 at149p7l10a18r65448), True.intro⟩, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at149p3l9a7r8 : Cell 149 802 3 9 7 false 8 :=
  at149p3l9batch0Ok.1

theorem at149p3l9a7r4 : Cell 149 802 3 9 7 false 4 :=
  at149p3l9batch0Ok.2.1

theorem at149p3l9a13r1442 : Cell 149 802 3 9 13 false 1442 :=
  at149p3l9batch0Ok.2.2.1

theorem at149p3l9a12r906 : Cell 149 802 3 9 12 false 906 :=
  at149p3l9batch0Ok.2.2.2.1

theorem at149p3l9a14r2538 : Cell 149 802 3 9 14 false 2538 :=
  at149p3l9batch0Ok.2.2.2.2.1

theorem at149p3l9a12r90 : Cell 149 802 3 9 12 false 90 :=
  at149p3l9batch0Ok.2.2.2.2.2.1

theorem at149p3l9a18r65454 : Cell 149 802 3 9 18 false 65454 :=
  at149p3l9batch0Ok.2.2.2.2.2.2.1

theorem at149p3l9a12r670 : Cell 149 802 3 9 12 false 670 :=
  at149p3l9batch0Ok.2.2.2.2.2.2.2.1

theorem at149p3l9a13r689 : Cell 149 802 3 9 13 false 689 :=
  at149p3l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at149p3l9a14r873 : Cell 149 802 3 9 14 false 873 :=
  at149p3l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at149p3l9a7r5 : Cell 149 802 3 9 7 false 5 :=
  at149p3l9batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at149p3l9a7r19 : Cell 149 802 3 9 7 false 19 :=
  at149p3l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p3l9a10r135 : Cell 149 802 3 9 10 false 135 :=
  at149p3l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p3l9a18r65447 : Cell 149 802 3 9 18 false 65447 :=
  at149p3l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private def at149p3l9batch1 : List Branch :=
  [⟨10, false, 151, [], 0x0b6b⟩,
   ⟨11, false, 559, [], 0x0c68⟩,
   ⟨11, false, 543, [], 0x0d6c0d680000⟩,
   ⟨6, true, 0, [], 0x0c6c0c6b00000c6b0c6a000000000c6b0c6b00000c6a0c6c0000000000000c6c0d6c0e670e670000000000000c6b0c6b000000000c6a0c6b00000c6b0c6c00000000000000000c6b0c6c00000c6b0c69000000000b6a0b6b000000000b6a0c6c0c6b000000000c6b0c6b00000c6c0c6700000000000000000000⟩,
   ⟨11, true, 80, [], 0x0d6c0d670000⟩,
   ⟨12, true, 1240, [], 0x0d67⟩,
   ⟨11, true, 888, [], 0x0c68⟩,
   ⟨17, true, 65444, [], 0x0c6f⟩,
   ⟨10, true, 484, [], 0x0c6c0c6b0000⟩,
   ⟨11, true, 724, [], 0x0c67⟩,
   ⟨11, true, 564, [], 0x0c6b⟩,
   ⟨11, true, 812, [], 0x0d680d670000⟩,
   ⟨10, true, 220, [], 0x0b6b⟩,
   ⟨9, true, 98, [], 0x0d670d6c00000d6c0d6b000000000c6c0c6b00000000⟩,
   ⟨9, true, 146, [], 0x0b6b0c670c6700000000⟩,
   ⟨10, true, 242, [], 0x0c6b0c6c0000⟩,
   ⟨5, true, 10, [(18, 65450)], 0x0c6b0c6c00000c6a0c6b000000000b6b0c6c0d6c0d6700000000000000000c6b0d670d6a000000000c6b0c6c000000000b6a0b6b0000000000000b6a0b6b00000b6b0c670c6b0000000000000b6b0c690c6b000000000b6a0b6b00000000000000000c6b0c6c00000c6b0c6a000000000c690c6c00000c6b0c6b0000000000000001126f0000116f0000106c00000f6d00000e6d00000d6c00000d6c0d6b000000000c6b0c6a000000000c6b0c6b00000c6a0c6c00000000000000000b6b0b6a00000c6b0c6800000b6a000000000b690b6b00000b6b0b6a00000000000000000000⟩,
   ⟨9, true, 38, [], 0x0d6c0d6800000c6b00000c6b0c6c00000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p3l9batch1Ok : proved 149 802 3 9 at149p3l9batch1 := by
  apply History.verify_sound (p := prefix3p9u149) prefix3p9u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨⟨(Cell.halves (i := 3) (l := 9) at149p6l10m18r65450 at149p7l10m18r65450), True.intro⟩, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at149p3l9a11r151 : Cell 149 802 3 9 11 false 151 :=
  at149p3l9batch1Ok.1

theorem at149p3l9a12r559 : Cell 149 802 3 9 12 false 559 :=
  at149p3l9batch1Ok.2.1

theorem at149p3l9a12r543 : Cell 149 802 3 9 12 false 543 :=
  at149p3l9batch1Ok.2.2.1

theorem at149p3l9m7r0 : Cell 149 802 3 9 7 true 0 :=
  at149p3l9batch1Ok.2.2.2.1

theorem at149p3l9m12r80 : Cell 149 802 3 9 12 true 80 :=
  at149p3l9batch1Ok.2.2.2.2.1

theorem at149p3l9m13r1240 : Cell 149 802 3 9 13 true 1240 :=
  at149p3l9batch1Ok.2.2.2.2.2.1

theorem at149p3l9m12r888 : Cell 149 802 3 9 12 true 888 :=
  at149p3l9batch1Ok.2.2.2.2.2.2.1

theorem at149p3l9m18r65444 : Cell 149 802 3 9 18 true 65444 :=
  at149p3l9batch1Ok.2.2.2.2.2.2.2.1

theorem at149p3l9m11r484 : Cell 149 802 3 9 11 true 484 :=
  at149p3l9batch1Ok.2.2.2.2.2.2.2.2.1

theorem at149p3l9m12r724 : Cell 149 802 3 9 12 true 724 :=
  at149p3l9batch1Ok.2.2.2.2.2.2.2.2.2.1

theorem at149p3l9m12r564 : Cell 149 802 3 9 12 true 564 :=
  at149p3l9batch1Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at149p3l9m12r812 : Cell 149 802 3 9 12 true 812 :=
  at149p3l9batch1Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p3l9m11r220 : Cell 149 802 3 9 11 true 220 :=
  at149p3l9batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p3l9m10r98 : Cell 149 802 3 9 10 true 98 :=
  at149p3l9batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p3l9m10r146 : Cell 149 802 3 9 10 true 146 :=
  at149p3l9batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p3l9m11r242 : Cell 149 802 3 9 11 true 242 :=
  at149p3l9batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p3l9m6r10 : Cell 149 802 3 9 6 true 10 :=
  at149p3l9batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p3l9m10r38 : Cell 149 802 3 9 10 true 38 :=
  at149p3l9batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private def at149p3l9batch2 : List Branch :=
  [⟨17, true, 65446, [], 0x0f6e⟩,
   ⟨9, true, 86, [], 0x0b6b0c670c6b00000000⟩,
   ⟨9, true, 142, [], 0x0b6b0c670c6800000000⟩,
   ⟨17, true, 65454, [], 0x0e6f⟩,
   ⟨9, true, 238, [], 0x0c6c0d6a0d6c000000000c6b0c6b00000000⟩,
   ⟨12, true, 158, [], 0x0d69⟩,
   ⟨11, true, 897, [], 0x0c67⟩,
   ⟨17, true, 65441, [], 0x0b6f⟩,
   ⟨11, true, 1009, [], 0x0d670d670000⟩,
   ⟨17, true, 65445, [], 0x0d6f⟩,
   ⟨10, true, 469, [], 0x0b6b⟩,
   ⟨10, true, 181, [], 0x0d680d6c00000c6c0000⟩,
   ⟨5, true, 13, [(18, 65453)], 0x0c6b0c6a00000c6c0c6b000000000b6b0d670d6700000c6b0000000000000c6b0d670d69000000000c6c0c6b000000000b6b0b6a0000000000000c6b0c6a00000b6b00000c6b0c6b00000c6a0c6c0000000000000c6b0c6c00000c6a0c6b000000000b6b0c690c6c000000000000000000000c6b0e670e6700000d6c000000000c6c0c6b000000000c6b0c6c00000c6a0c6b00000000000000011267000011670000106700000f6700000e6c00000d6b00000c6c00000d670d6c00000c6b000000000c6b0c6b00000c6a0c6c00000000000000000b6a0b6b00000b6b0c670c6c0000000000000b6b0b6a00000b6b0c6a0c6b000000000000000000000000⟩,
   ⟨10, true, 67, [], 0x0c670c6b0000⟩,
   ⟨10, true, 99, [], 0x0c6c0c6b0000⟩,
   ⟨11, true, 819, [], 0x0c68⟩,
   ⟨12, true, 587, [], 0x0d67⟩,
   ⟨6, true, 27, [], 0x0c6c0c6b00000c6a0c6b000000000b6a0c6b0c6b0000000000000c6b0d670d6a000000000c6b0c6c000000000c6c0c6700000b6b0000000000000c6b0c6900000b6b00000b6b0c670c6c0000000000000b6b0c6b0c69000000000b6b0b6a0000000000000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p3l9batch2Ok : proved 149 802 3 9 at149p3l9batch2 := by
  apply History.verify_sound (p := prefix3p9u149) prefix3p9u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨⟨(Cell.halves (i := 3) (l := 9) at149p6l10m18r65453 at149p7l10m18r65453), True.intro⟩, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at149p3l9m18r65446 : Cell 149 802 3 9 18 true 65446 :=
  at149p3l9batch2Ok.1

theorem at149p3l9m10r86 : Cell 149 802 3 9 10 true 86 :=
  at149p3l9batch2Ok.2.1

theorem at149p3l9m10r142 : Cell 149 802 3 9 10 true 142 :=
  at149p3l9batch2Ok.2.2.1

theorem at149p3l9m18r65454 : Cell 149 802 3 9 18 true 65454 :=
  at149p3l9batch2Ok.2.2.2.1

theorem at149p3l9m10r238 : Cell 149 802 3 9 10 true 238 :=
  at149p3l9batch2Ok.2.2.2.2.1

theorem at149p3l9m13r158 : Cell 149 802 3 9 13 true 158 :=
  at149p3l9batch2Ok.2.2.2.2.2.1

theorem at149p3l9m12r897 : Cell 149 802 3 9 12 true 897 :=
  at149p3l9batch2Ok.2.2.2.2.2.2.1

theorem at149p3l9m18r65441 : Cell 149 802 3 9 18 true 65441 :=
  at149p3l9batch2Ok.2.2.2.2.2.2.2.1

theorem at149p3l9m12r1009 : Cell 149 802 3 9 12 true 1009 :=
  at149p3l9batch2Ok.2.2.2.2.2.2.2.2.1

theorem at149p3l9m18r65445 : Cell 149 802 3 9 18 true 65445 :=
  at149p3l9batch2Ok.2.2.2.2.2.2.2.2.2.1

theorem at149p3l9m11r469 : Cell 149 802 3 9 11 true 469 :=
  at149p3l9batch2Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at149p3l9m11r181 : Cell 149 802 3 9 11 true 181 :=
  at149p3l9batch2Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p3l9m6r13 : Cell 149 802 3 9 6 true 13 :=
  at149p3l9batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p3l9m11r67 : Cell 149 802 3 9 11 true 67 :=
  at149p3l9batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p3l9m11r99 : Cell 149 802 3 9 11 true 99 :=
  at149p3l9batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p3l9m12r819 : Cell 149 802 3 9 12 true 819 :=
  at149p3l9batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p3l9m13r587 : Cell 149 802 3 9 13 true 587 :=
  at149p3l9batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p3l9m7r27 : Cell 149 802 3 9 7 true 27 :=
  at149p3l9batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private def at149p3l9batch3 : List Branch :=
  [⟨11, true, 7, [], 0x0c6b⟩,
   ⟨13, true, 2551, [], 0x0d67⟩,
   ⟨17, true, 65455, [], 0x0d6f⟩,
   ⟨10, true, 367, [], 0x0c6b0c6c0000⟩,
   ⟨10, true, 351, [], 0x0c6c0d6c0e670c6d000000000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p3l9batch3Ok : proved 149 802 3 9 at149p3l9batch3 := by
  apply History.verify_sound (p := prefix3p9u149) prefix3p9u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at149p3l9m12r7 : Cell 149 802 3 9 12 true 7 :=
  at149p3l9batch3Ok.1

theorem at149p3l9m14r2551 : Cell 149 802 3 9 14 true 2551 :=
  at149p3l9batch3Ok.2.1

theorem at149p3l9m18r65455 : Cell 149 802 3 9 18 true 65455 :=
  at149p3l9batch3Ok.2.2.1

theorem at149p3l9m11r367 : Cell 149 802 3 9 11 true 367 :=
  at149p3l9batch3Ok.2.2.2.1

theorem at149p3l9m11r351 : Cell 149 802 3 9 11 true 351 :=
  at149p3l9batch3Ok.2.2.2.2.1

theorem at149p3l9a18r65452 : Cell 149 802 3 9 18 false 65452 :=
  (Cell.halves (i := 3) (l := 9) at149p6l10a18r65452 at149p7l10a18r65452)

theorem at149p3l9a18r65450 : Cell 149 802 3 9 18 false 65450 :=
  (Cell.halves (i := 3) (l := 9) at149p6l10a18r65450 at149p7l10a18r65450)

theorem at149p3l9a18r65446 : Cell 149 802 3 9 18 false 65446 :=
  (Cell.halves (i := 3) (l := 9) at149p6l10a18r65446 at149p7l10a18r65446)

theorem at149p3l9a18r65449 : Cell 149 802 3 9 18 false 65449 :=
  (Cell.halves (i := 3) (l := 9) at149p6l10a18r65449 at149p7l10a18r65449)

theorem at149p3l9a18r65453 : Cell 149 802 3 9 18 false 65453 :=
  (Cell.halves (i := 3) (l := 9) at149p6l10a18r65453 at149p7l10a18r65453)

theorem at149p3l9a18r65451 : Cell 149 802 3 9 18 false 65451 :=
  (Cell.halves (i := 3) (l := 9) at149p6l10a18r65451 at149p7l10a18r65451)

theorem at149p3l9m18r65448 : Cell 149 802 3 9 18 true 65448 :=
  (Cell.halves (i := 3) (l := 9) at149p6l10m18r65448 at149p7l10m18r65448)

theorem at149p3l9m18r65452 : Cell 149 802 3 9 18 true 65452 :=
  (Cell.halves (i := 3) (l := 9) at149p6l10m18r65452 at149p7l10m18r65452)

theorem at149p3l9m18r65449 : Cell 149 802 3 9 18 true 65449 :=
  (Cell.halves (i := 3) (l := 9) at149p6l10m18r65449 at149p7l10m18r65449)

theorem at149p3l9m18r65451 : Cell 149 802 3 9 18 true 65451 :=
  (Cell.halves (i := 3) (l := 9) at149p6l10m18r65451 at149p7l10m18r65451)

theorem at149p3l9m18r65447 : Cell 149 802 3 9 18 true 65447 :=
  (Cell.halves (i := 3) (l := 9) at149p6l10m18r65447 at149p7l10m18r65447)

end CollatzLocal.Narrow.TwinClaim
end
