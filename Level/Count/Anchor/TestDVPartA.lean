module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixA
public import Level.Count.Angles.PrefixC

/-! # The unmarked estimate at binary skip 125 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at125p0l12batch0 : List Branch :=
  [⟨11, false, 116, [], 0x0d5b0d5b0000⟩,
   ⟨11, false, 466, [], 0x0c5b⟩,
   ⟨10, false, 42, [], 0x0b5d⟩,
   ⟨10, false, 486, [], 0x0b5d⟩,
   ⟨10, false, 14, [], 0x0b5e⟩,
   ⟨11, false, 25, [], 0x0c5b⟩,
   ⟨10, false, 227, [], 0x0b5e⟩,
   ⟨10, false, 275, [], 0x0b5d⟩,
   ⟨10, false, 171, [], 0x0c5e0c5d0000⟩,
   ⟨10, true, 384, [], 0x0b5e⟩,
   ⟨9, true, 112, [], 0x0c5e0c5d00000c5b0c5e00000000⟩,
   ⟨9, true, 136, [], 0x0b5e0b5d0000⟩,
   ⟨10, true, 360, [], 0x0b5d⟩,
   ⟨9, true, 4, [], 0x0b5e0b5d0000⟩,
   ⟨11, true, 20, [], 0x0c5b⟩,
   ⟨10, true, 428, [], 0x0c5e0d5f0d5b00000000⟩,
   ⟨11, true, 412, [], 0x0c5b⟩,
   ⟨8, true, 98, [], 0x0b5d0b5e00000b5c0b5e00000000⟩,
   ⟨8, true, 114, [], 0x0b5e0b5e00000b5d0b5e00000000⟩,
   ⟨10, true, 298, [], 0x0c5e0c5b0000⟩,
   ⟨10, true, 106, [], 0x0b5e⟩,
   ⟨7, true, 58, [], 0x0c5e0c5e00000c5e0d5f0d5b0000000000000b5d0b5e000000000d5f0d5b00000c5f00000c5e0c5d000000000b5d0b5e000000000000⟩,
   ⟨11, true, 134, [], 0x0d5b0d5b0000⟩,
   ⟨8, true, 46, [], 0x0d5f0d5d00000c5e00000c5e0c5f000000000b5e0c5e0c5c000000000000⟩,
   ⟨8, true, 62, [], 0x0b5e0c5d0c5e000000000b5d0b5e00000000⟩,
   ⟨10, true, 497, [], 0x0b5e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at125p0l12batch0Ok : proved 125 794 0 12 at125p0l12batch0 := by
  apply History.verify_sound (p := prefix0p12u125) prefix0p12u125Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at125p0l12a12r116 : Cell 125 794 0 12 12 false 116 :=
  at125p0l12batch0Ok.1

theorem at125p0l12a12r466 : Cell 125 794 0 12 12 false 466 :=
  at125p0l12batch0Ok.2.1

theorem at125p0l12a11r42 : Cell 125 794 0 12 11 false 42 :=
  at125p0l12batch0Ok.2.2.1

theorem at125p0l12a11r486 : Cell 125 794 0 12 11 false 486 :=
  at125p0l12batch0Ok.2.2.2.1

theorem at125p0l12a11r14 : Cell 125 794 0 12 11 false 14 :=
  at125p0l12batch0Ok.2.2.2.2.1

theorem at125p0l12a12r25 : Cell 125 794 0 12 12 false 25 :=
  at125p0l12batch0Ok.2.2.2.2.2.1

theorem at125p0l12a11r227 : Cell 125 794 0 12 11 false 227 :=
  at125p0l12batch0Ok.2.2.2.2.2.2.1

theorem at125p0l12a11r275 : Cell 125 794 0 12 11 false 275 :=
  at125p0l12batch0Ok.2.2.2.2.2.2.2.1

theorem at125p0l12a11r171 : Cell 125 794 0 12 11 false 171 :=
  at125p0l12batch0Ok.2.2.2.2.2.2.2.2.1

theorem at125p0l12m11r384 : Cell 125 794 0 12 11 true 384 :=
  at125p0l12batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at125p0l12m10r112 : Cell 125 794 0 12 10 true 112 :=
  at125p0l12batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at125p0l12m10r136 : Cell 125 794 0 12 10 true 136 :=
  at125p0l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at125p0l12m11r360 : Cell 125 794 0 12 11 true 360 :=
  at125p0l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at125p0l12m10r4 : Cell 125 794 0 12 10 true 4 :=
  at125p0l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at125p0l12m12r20 : Cell 125 794 0 12 12 true 20 :=
  at125p0l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at125p0l12m11r428 : Cell 125 794 0 12 11 true 428 :=
  at125p0l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at125p0l12m12r412 : Cell 125 794 0 12 12 true 412 :=
  at125p0l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at125p0l12m9r98 : Cell 125 794 0 12 9 true 98 :=
  at125p0l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at125p0l12m9r114 : Cell 125 794 0 12 9 true 114 :=
  at125p0l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at125p0l12m11r298 : Cell 125 794 0 12 11 true 298 :=
  at125p0l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at125p0l12m11r106 : Cell 125 794 0 12 11 true 106 :=
  at125p0l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at125p0l12m8r58 : Cell 125 794 0 12 8 true 58 :=
  at125p0l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at125p0l12m12r134 : Cell 125 794 0 12 12 true 134 :=
  at125p0l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at125p0l12m9r46 : Cell 125 794 0 12 9 true 46 :=
  at125p0l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at125p0l12m9r62 : Cell 125 794 0 12 9 true 62 :=
  at125p0l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at125p0l12m11r497 : Cell 125 794 0 12 11 true 497 :=
  at125p0l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private def at125p0l12batch1 : List Branch :=
  [⟨9, true, 73, [], 0x0b5d0b5e0000⟩,
   ⟨9, true, 249, [], 0x0c5e0d5b0d5f000000000c5e0c5d00000000⟩,
   ⟨11, true, 781, [], 0x0c5b⟩,
   ⟨10, true, 109, [], 0x0b5e⟩,
   ⟨10, true, 451, [], 0x0c5e0c5e0000⟩,
   ⟨9, true, 43, [], 0x0b5e0b5d0000⟩,
   ⟨8, true, 123, [], 0x0c5e0c5e00000c5d0c5e000000000c5e0c5c00000b5e00000000⟩,
   ⟨10, true, 327, [], 0x0c5b0c5b0000⟩,
   ⟨10, true, 231, [], 0x0b5d⟩,
   ⟨9, true, 47, [], 0x0c5d0c5e00000b5e0000⟩,
   ⟨11, true, 767, [], 0x0c5e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at125p0l12batch1Ok : proved 125 794 0 12 at125p0l12batch1 := by
  apply History.verify_sound (p := prefix0p12u125) prefix0p12u125Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at125p0l12m10r73 : Cell 125 794 0 12 10 true 73 :=
  at125p0l12batch1Ok.1

theorem at125p0l12m10r249 : Cell 125 794 0 12 10 true 249 :=
  at125p0l12batch1Ok.2.1

theorem at125p0l12m12r781 : Cell 125 794 0 12 12 true 781 :=
  at125p0l12batch1Ok.2.2.1

theorem at125p0l12m11r109 : Cell 125 794 0 12 11 true 109 :=
  at125p0l12batch1Ok.2.2.2.1

theorem at125p0l12m11r451 : Cell 125 794 0 12 11 true 451 :=
  at125p0l12batch1Ok.2.2.2.2.1

theorem at125p0l12m10r43 : Cell 125 794 0 12 10 true 43 :=
  at125p0l12batch1Ok.2.2.2.2.2.1

theorem at125p0l12m9r123 : Cell 125 794 0 12 9 true 123 :=
  at125p0l12batch1Ok.2.2.2.2.2.2.1

theorem at125p0l12m11r327 : Cell 125 794 0 12 11 true 327 :=
  at125p0l12batch1Ok.2.2.2.2.2.2.2.1

theorem at125p0l12m11r231 : Cell 125 794 0 12 11 true 231 :=
  at125p0l12batch1Ok.2.2.2.2.2.2.2.2.1

theorem at125p0l12m10r47 : Cell 125 794 0 12 10 true 47 :=
  at125p0l12batch1Ok.2.2.2.2.2.2.2.2.2.1

theorem at125p0l12m12r767 : Cell 125 794 0 12 12 true 767 :=
  at125p0l12batch1Ok.2.2.2.2.2.2.2.2.2.2.1

private def at125p1l12batch0 : List Branch :=
  [⟨11, false, 116, [], 0x0c5b⟩,
   ⟨11, false, 466, [], 0x0c5b⟩,
   ⟨10, false, 42, [], 0x0b5b⟩,
   ⟨10, false, 486, [], 0x0b5b⟩,
   ⟨10, false, 14, [], 0x0b5b⟩,
   ⟨11, false, 25, [], 0x0c5b⟩,
   ⟨10, false, 227, [], 0x0b5b⟩,
   ⟨10, false, 275, [], 0x0b5b⟩,
   ⟨10, false, 171, [], 0x0c5b0c5b0000⟩,
   ⟨10, true, 384, [], 0x0b5b⟩,
   ⟨9, true, 112, [], 0x0b5e0c5b0c5b00000000⟩,
   ⟨9, true, 136, [], 0x0b5b0b5d0000⟩,
   ⟨10, true, 360, [], 0x0b5b⟩,
   ⟨9, true, 4, [], 0x0b5d0b5b0000⟩,
   ⟨11, true, 20, [], 0x0c5b⟩,
   ⟨10, true, 428, [], 0x0b5e⟩,
   ⟨11, true, 412, [], 0x0c5b⟩,
   ⟨8, true, 98, [], 0x0b5b0b5b00000a5d0000⟩,
   ⟨8, true, 114, [], 0x0b5d0b5d00000b5e0c5b0c5b000000000000⟩,
   ⟨10, true, 298, [], 0x0b5b⟩,
   ⟨10, true, 106, [], 0x0b5c⟩,
   ⟨7, true, 58, [], 0x0c5b0c5e00000b5e00000b5c0b5d000000000d5d0d5b00000c5b00000b5e00000b5d0c5b0c5b0000000000000000⟩,
   ⟨11, true, 134, [], 0x0c5b⟩,
   ⟨8, true, 46, [], 0x0b5e0d5b0d5b00000c5b000000000b5d0b5d00000000⟩,
   ⟨8, true, 62, [], 0x0b5d0b5e00000b5b0b5b00000000⟩,
   ⟨10, true, 497, [], 0x0c5b0c5b0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at125p1l12batch0Ok : proved 125 794 1 12 at125p1l12batch0 := by
  apply History.verify_sound (p := prefix1p12u125) prefix1p12u125Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at125p1l12a12r116 : Cell 125 794 1 12 12 false 116 :=
  at125p1l12batch0Ok.1

theorem at125p1l12a12r466 : Cell 125 794 1 12 12 false 466 :=
  at125p1l12batch0Ok.2.1

theorem at125p1l12a11r42 : Cell 125 794 1 12 11 false 42 :=
  at125p1l12batch0Ok.2.2.1

theorem at125p1l12a11r486 : Cell 125 794 1 12 11 false 486 :=
  at125p1l12batch0Ok.2.2.2.1

theorem at125p1l12a11r14 : Cell 125 794 1 12 11 false 14 :=
  at125p1l12batch0Ok.2.2.2.2.1

theorem at125p1l12a12r25 : Cell 125 794 1 12 12 false 25 :=
  at125p1l12batch0Ok.2.2.2.2.2.1

theorem at125p1l12a11r227 : Cell 125 794 1 12 11 false 227 :=
  at125p1l12batch0Ok.2.2.2.2.2.2.1

theorem at125p1l12a11r275 : Cell 125 794 1 12 11 false 275 :=
  at125p1l12batch0Ok.2.2.2.2.2.2.2.1

theorem at125p1l12a11r171 : Cell 125 794 1 12 11 false 171 :=
  at125p1l12batch0Ok.2.2.2.2.2.2.2.2.1

theorem at125p1l12m11r384 : Cell 125 794 1 12 11 true 384 :=
  at125p1l12batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at125p1l12m10r112 : Cell 125 794 1 12 10 true 112 :=
  at125p1l12batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at125p1l12m10r136 : Cell 125 794 1 12 10 true 136 :=
  at125p1l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at125p1l12m11r360 : Cell 125 794 1 12 11 true 360 :=
  at125p1l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at125p1l12m10r4 : Cell 125 794 1 12 10 true 4 :=
  at125p1l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at125p1l12m12r20 : Cell 125 794 1 12 12 true 20 :=
  at125p1l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at125p1l12m11r428 : Cell 125 794 1 12 11 true 428 :=
  at125p1l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at125p1l12m12r412 : Cell 125 794 1 12 12 true 412 :=
  at125p1l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at125p1l12m9r98 : Cell 125 794 1 12 9 true 98 :=
  at125p1l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at125p1l12m9r114 : Cell 125 794 1 12 9 true 114 :=
  at125p1l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at125p1l12m11r298 : Cell 125 794 1 12 11 true 298 :=
  at125p1l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at125p1l12m11r106 : Cell 125 794 1 12 11 true 106 :=
  at125p1l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at125p1l12m8r58 : Cell 125 794 1 12 8 true 58 :=
  at125p1l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at125p1l12m12r134 : Cell 125 794 1 12 12 true 134 :=
  at125p1l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at125p1l12m9r46 : Cell 125 794 1 12 9 true 46 :=
  at125p1l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at125p1l12m9r62 : Cell 125 794 1 12 9 true 62 :=
  at125p1l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at125p1l12m11r497 : Cell 125 794 1 12 11 true 497 :=
  at125p1l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private def at125p1l12batch1 : List Branch :=
  [⟨9, true, 73, [], 0x0b5b0b5b0000⟩,
   ⟨9, true, 249, [], 0x0b5e0b5d0000⟩,
   ⟨11, true, 781, [], 0x0c5b⟩,
   ⟨10, true, 109, [], 0x0c5b0c5b0000⟩,
   ⟨10, true, 451, [], 0x0c5e0d5b0d5b00000000⟩,
   ⟨9, true, 43, [], 0x0b5b0b5e0000⟩,
   ⟨8, true, 123, [], 0x0c5b0c5e00000c5b0c5b000000000b5e0b5d00000000⟩,
   ⟨10, true, 327, [], 0x0b5b⟩,
   ⟨10, true, 231, [], 0x0b5b⟩,
   ⟨9, true, 47, [], 0x0b5d0c5b0c5b00000000⟩,
   ⟨11, true, 767, [], 0x0c5b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at125p1l12batch1Ok : proved 125 794 1 12 at125p1l12batch1 := by
  apply History.verify_sound (p := prefix1p12u125) prefix1p12u125Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at125p1l12m10r73 : Cell 125 794 1 12 10 true 73 :=
  at125p1l12batch1Ok.1

theorem at125p1l12m10r249 : Cell 125 794 1 12 10 true 249 :=
  at125p1l12batch1Ok.2.1

theorem at125p1l12m12r781 : Cell 125 794 1 12 12 true 781 :=
  at125p1l12batch1Ok.2.2.1

theorem at125p1l12m11r109 : Cell 125 794 1 12 11 true 109 :=
  at125p1l12batch1Ok.2.2.2.1

theorem at125p1l12m11r451 : Cell 125 794 1 12 11 true 451 :=
  at125p1l12batch1Ok.2.2.2.2.1

theorem at125p1l12m10r43 : Cell 125 794 1 12 10 true 43 :=
  at125p1l12batch1Ok.2.2.2.2.2.1

theorem at125p1l12m9r123 : Cell 125 794 1 12 9 true 123 :=
  at125p1l12batch1Ok.2.2.2.2.2.2.1

theorem at125p1l12m11r327 : Cell 125 794 1 12 11 true 327 :=
  at125p1l12batch1Ok.2.2.2.2.2.2.2.1

theorem at125p1l12m11r231 : Cell 125 794 1 12 11 true 231 :=
  at125p1l12batch1Ok.2.2.2.2.2.2.2.2.1

theorem at125p1l12m10r47 : Cell 125 794 1 12 10 true 47 :=
  at125p1l12batch1Ok.2.2.2.2.2.2.2.2.2.1

theorem at125p1l12m12r767 : Cell 125 794 1 12 12 true 767 :=
  at125p1l12batch1Ok.2.2.2.2.2.2.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
