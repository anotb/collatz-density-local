module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAB
public import Level.Count.Angles.PrefixAK
public import Level.Count.Angles.PrefixL
public import Level.Count.Angles.PrefixAS

/-! # The unmarked estimate at binary skip 101 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at101p8l11batch0 : List Branch :=
  [⟨16, false, 32708, [], 0x0b4e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at101p8l11batch0Ok : proved 101 644 8 11 at101p8l11batch0 := by
  apply History.verify_sound (p := prefix8p11u101) prefix8p11u101Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at101p8l11a17r32708 : Cell 101 644 8 11 17 false 32708 :=
  at101p8l11batch0Ok.1

private def at101p9l11batch0 : List Branch :=
  [⟨16, false, 32708, [], 0x0a52⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at101p9l11batch0Ok : proved 101 644 9 11 at101p9l11batch0 := by
  apply History.verify_sound (p := prefix9p11u101) prefix9p11u101Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at101p9l11a17r32708 : Cell 101 644 9 11 17 false 32708 :=
  at101p9l11batch0Ok.1

private def at101p4l10batch0 : List Branch :=
  [⟨11, false, 448, [], 0x0d4a0d4a0000⟩,
   ⟨16, false, 32704, [], 0x0a51⟩,
   ⟨10, false, 240, [], 0x0b4a⟩,
   ⟨9, false, 8, [], 0x0b4a0b4d0000⟩,
   ⟨10, false, 388, [], 0x0b4a⟩,
   ⟨16, false, 32706, [], 0x0b51⟩,
   ⟨8, false, 98, [], 0x094c⟩,
   ⟨8, false, 6, [], 0x0a4c0b4a0b4d00000000⟩,
   ⟨16, false, 32705, [], 0x0c4f⟩,
   ⟨10, false, 289, [], 0x0b4a⟩,
   ⟨7, false, 49, [], 0x0a4a0a4a0000094c0000⟩,
   ⟨10, false, 5, [], 0x0b4b⟩,
   ⟨16, false, 32709, [], 0x0c50⟩,
   ⟨9, false, 181, [], 0x0a4a⟩,
   ⟨9, false, 77, [], 0x0a4a⟩,
   ⟨9, false, 61, [], 0x0b4a0c4a0c4a00000000⟩,
   ⟨16, false, 16323, [], 0x114a⟩,
   ⟨16, false, 32707, [], 0x0c51⟩,
   ⟨7, false, 35, [], 0x094b094c0000⟩,
   ⟨10, false, 347, [], 0x0b4a⟩,
   ⟨11, false, 719, [], 0x0c4a⟩,
   ⟨9, true, 128, [], 0x0a4d⟩,
   ⟨12, true, 960, [], 0x0d4a⟩,
   ⟨16, true, 32704, [], 0x0b51⟩,
   ⟨9, true, 176, [], 0x0a4a⟩,
   ⟨10, true, 456, [], 0x0d4a0d4a00000c4a0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at101p4l10batch0Ok : proved 101 644 4 10 at101p4l10batch0 := by
  apply History.verify_sound (p := prefix4p10u101) prefix4p10u101Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at101p4l10a12r448 : Cell 101 644 4 10 12 false 448 :=
  at101p4l10batch0Ok.1

theorem at101p4l10a17r32704 : Cell 101 644 4 10 17 false 32704 :=
  at101p4l10batch0Ok.2.1

theorem at101p4l10a11r240 : Cell 101 644 4 10 11 false 240 :=
  at101p4l10batch0Ok.2.2.1

theorem at101p4l10a10r8 : Cell 101 644 4 10 10 false 8 :=
  at101p4l10batch0Ok.2.2.2.1

theorem at101p4l10a11r388 : Cell 101 644 4 10 11 false 388 :=
  at101p4l10batch0Ok.2.2.2.2.1

theorem at101p4l10a17r32706 : Cell 101 644 4 10 17 false 32706 :=
  at101p4l10batch0Ok.2.2.2.2.2.1

theorem at101p4l10a9r98 : Cell 101 644 4 10 9 false 98 :=
  at101p4l10batch0Ok.2.2.2.2.2.2.1

theorem at101p4l10a9r6 : Cell 101 644 4 10 9 false 6 :=
  at101p4l10batch0Ok.2.2.2.2.2.2.2.1

theorem at101p4l10a17r32705 : Cell 101 644 4 10 17 false 32705 :=
  at101p4l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at101p4l10a11r289 : Cell 101 644 4 10 11 false 289 :=
  at101p4l10batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at101p4l10a8r49 : Cell 101 644 4 10 8 false 49 :=
  at101p4l10batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at101p4l10a11r5 : Cell 101 644 4 10 11 false 5 :=
  at101p4l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p4l10a17r32709 : Cell 101 644 4 10 17 false 32709 :=
  at101p4l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p4l10a10r181 : Cell 101 644 4 10 10 false 181 :=
  at101p4l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p4l10a10r77 : Cell 101 644 4 10 10 false 77 :=
  at101p4l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p4l10a10r61 : Cell 101 644 4 10 10 false 61 :=
  at101p4l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p4l10a17r16323 : Cell 101 644 4 10 17 false 16323 :=
  at101p4l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p4l10a17r32707 : Cell 101 644 4 10 17 false 32707 :=
  at101p4l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p4l10a8r35 : Cell 101 644 4 10 8 false 35 :=
  at101p4l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p4l10a11r347 : Cell 101 644 4 10 11 false 347 :=
  at101p4l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p4l10a12r719 : Cell 101 644 4 10 12 false 719 :=
  at101p4l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p4l10m10r128 : Cell 101 644 4 10 10 true 128 :=
  at101p4l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p4l10m13r960 : Cell 101 644 4 10 13 true 960 :=
  at101p4l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p4l10m17r32704 : Cell 101 644 4 10 17 true 32704 :=
  at101p4l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p4l10m10r176 : Cell 101 644 4 10 10 true 176 :=
  at101p4l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p4l10m11r456 : Cell 101 644 4 10 11 true 456 :=
  at101p4l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private def at101p4l10batch1 : List Branch :=
  [⟨10, true, 360, [], 0x0b4a⟩,
   ⟨7, true, 24, [], 0x094c0a4d0a4a00000000⟩,
   ⟨9, true, 68, [], 0x0b4a0b4a0000⟩,
   ⟨16, true, 32708, [], 0x0d50⟩,
   ⟨8, true, 116, [], 0x0a4a0b4a0b4a00000000⟩,
   ⟨11, true, 204, [], 0x0c4a⟩,
   ⟨8, true, 44, [], 0x094c⟩,
   ⟨10, true, 156, [], 0x0b4d⟩,
   ⟨10, true, 188, [], 0x0b4b⟩,
   ⟨16, true, 32706, [], 0x0c50⟩,
   ⟨9, true, 242, [], 0x0a4a⟩,
   ⟨9, true, 74, [], 0x0a4a⟩,
   ⟨7, true, 26, [], 0x0a4b0a4a00000a4c0a4a00000000⟩,
   ⟨9, true, 250, [], 0x0b4a0b4a0000⟩,
   ⟨16, true, 32710, [], 0x0b51⟩,
   ⟨9, true, 150, [], 0x0b4a0b4a0000⟩,
   ⟨10, true, 110, [], 0x0b4a⟩,
   ⟨7, true, 62, [], 0x0a4b0a4c00000d4f0d4a00000c4e00000b4d00000a4c00000000⟩,
   ⟨16, true, 32705, [], 0x0b51⟩,
   ⟨9, true, 97, [], 0x0a4a⟩,
   ⟨10, true, 337, [], 0x0b4a⟩,
   ⟨7, true, 25, [], 0x094c0a4c0a4a00000000⟩,
   ⟨16, true, 32709, [], 0x0c50⟩,
   ⟨11, true, 501, [], 0x0c4a⟩,
   ⟨9, true, 141, [], 0x0b4a0b4a0000⟩,
   ⟨9, true, 125, [], 0x0a4d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at101p4l10batch1Ok : proved 101 644 4 10 at101p4l10batch1 := by
  apply History.verify_sound (p := prefix4p10u101) prefix4p10u101Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at101p4l10m11r360 : Cell 101 644 4 10 11 true 360 :=
  at101p4l10batch1Ok.1

theorem at101p4l10m8r24 : Cell 101 644 4 10 8 true 24 :=
  at101p4l10batch1Ok.2.1

theorem at101p4l10m10r68 : Cell 101 644 4 10 10 true 68 :=
  at101p4l10batch1Ok.2.2.1

theorem at101p4l10m17r32708 : Cell 101 644 4 10 17 true 32708 :=
  at101p4l10batch1Ok.2.2.2.1

theorem at101p4l10m9r116 : Cell 101 644 4 10 9 true 116 :=
  at101p4l10batch1Ok.2.2.2.2.1

theorem at101p4l10m12r204 : Cell 101 644 4 10 12 true 204 :=
  at101p4l10batch1Ok.2.2.2.2.2.1

theorem at101p4l10m9r44 : Cell 101 644 4 10 9 true 44 :=
  at101p4l10batch1Ok.2.2.2.2.2.2.1

theorem at101p4l10m11r156 : Cell 101 644 4 10 11 true 156 :=
  at101p4l10batch1Ok.2.2.2.2.2.2.2.1

theorem at101p4l10m11r188 : Cell 101 644 4 10 11 true 188 :=
  at101p4l10batch1Ok.2.2.2.2.2.2.2.2.1

theorem at101p4l10m17r32706 : Cell 101 644 4 10 17 true 32706 :=
  at101p4l10batch1Ok.2.2.2.2.2.2.2.2.2.1

theorem at101p4l10m10r242 : Cell 101 644 4 10 10 true 242 :=
  at101p4l10batch1Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at101p4l10m10r74 : Cell 101 644 4 10 10 true 74 :=
  at101p4l10batch1Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p4l10m8r26 : Cell 101 644 4 10 8 true 26 :=
  at101p4l10batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p4l10m10r250 : Cell 101 644 4 10 10 true 250 :=
  at101p4l10batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p4l10m17r32710 : Cell 101 644 4 10 17 true 32710 :=
  at101p4l10batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p4l10m10r150 : Cell 101 644 4 10 10 true 150 :=
  at101p4l10batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p4l10m11r110 : Cell 101 644 4 10 11 true 110 :=
  at101p4l10batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p4l10m8r62 : Cell 101 644 4 10 8 true 62 :=
  at101p4l10batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p4l10m17r32705 : Cell 101 644 4 10 17 true 32705 :=
  at101p4l10batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p4l10m10r97 : Cell 101 644 4 10 10 true 97 :=
  at101p4l10batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p4l10m11r337 : Cell 101 644 4 10 11 true 337 :=
  at101p4l10batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p4l10m8r25 : Cell 101 644 4 10 8 true 25 :=
  at101p4l10batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p4l10m17r32709 : Cell 101 644 4 10 17 true 32709 :=
  at101p4l10batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p4l10m12r501 : Cell 101 644 4 10 12 true 501 :=
  at101p4l10batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p4l10m10r141 : Cell 101 644 4 10 10 true 141 :=
  at101p4l10batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at101p4l10m10r125 : Cell 101 644 4 10 10 true 125 :=
  at101p4l10batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private def at101p4l10batch2 : List Branch :=
  [⟨10, true, 67, [], 0x0b4a⟩,
   ⟨16, true, 32707, [], 0x0c51⟩,
   ⟨10, true, 211, [], 0x0b4d⟩,
   ⟨7, true, 11, [], 0x0b4d0b4b00000a4d00000a4c0b4c0b4d000000000000⟩,
   ⟨9, true, 155, [], 0x0b4a0c4a0c4a00000000⟩,
   ⟨11, true, 199, [], 0x0c4a⟩,
   ⟨10, true, 15, [], 0x0b4a⟩,
   ⟨16, true, 32703, [], 0x0a51⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at101p4l10batch2Ok : proved 101 644 4 10 at101p4l10batch2 := by
  apply History.verify_sound (p := prefix4p10u101) prefix4p10u101Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at101p4l10m11r67 : Cell 101 644 4 10 11 true 67 :=
  at101p4l10batch2Ok.1

theorem at101p4l10m17r32707 : Cell 101 644 4 10 17 true 32707 :=
  at101p4l10batch2Ok.2.1

theorem at101p4l10m11r211 : Cell 101 644 4 10 11 true 211 :=
  at101p4l10batch2Ok.2.2.1

theorem at101p4l10m8r11 : Cell 101 644 4 10 8 true 11 :=
  at101p4l10batch2Ok.2.2.2.1

theorem at101p4l10m10r155 : Cell 101 644 4 10 10 true 155 :=
  at101p4l10batch2Ok.2.2.2.2.1

theorem at101p4l10m12r199 : Cell 101 644 4 10 12 true 199 :=
  at101p4l10batch2Ok.2.2.2.2.2.1

theorem at101p4l10m11r15 : Cell 101 644 4 10 11 true 15 :=
  at101p4l10batch2Ok.2.2.2.2.2.2.1

theorem at101p4l10m17r32703 : Cell 101 644 4 10 17 true 32703 :=
  at101p4l10batch2Ok.2.2.2.2.2.2.2.1

theorem at101p4l10a17r32708 : Cell 101 644 4 10 17 false 32708 :=
  (Cell.halves (i := 4) (l := 10) at101p8l11a17r32708 at101p9l11a17r32708)

private def at101p10l11batch0 : List Branch :=
  [⟨16, true, 32707, [], 0x0c4e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at101p10l11batch0Ok : proved 101 644 10 11 at101p10l11batch0 := by
  apply History.verify_sound (p := prefix10p11u101) prefix10p11u101Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at101p10l11m17r32707 : Cell 101 644 10 11 17 true 32707 :=
  at101p10l11batch0Ok.1

private def at101p11l11batch0 : List Branch :=
  [⟨16, true, 32707, [], 0x0a52⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at101p11l11batch0Ok : proved 101 644 11 11 at101p11l11batch0 := by
  apply History.verify_sound (p := prefix11p11u101) prefix11p11u101Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at101p11l11m17r32707 : Cell 101 644 11 11 17 true 32707 :=
  at101p11l11batch0Ok.1

end CollatzLocal.Narrow.TwinClaim
end
