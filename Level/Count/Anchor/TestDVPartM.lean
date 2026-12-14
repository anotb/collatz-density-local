module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixCS
public import Level.Count.Anchor.TestDVPartK
public import Level.Count.Anchor.TestDVPartL
public import Level.Count.Angles.PrefixU
public import Level.Count.Angles.PrefixBL
public import Level.Count.Angles.PrefixBN
public import Level.Count.Angles.PrefixZ

/-! # The unmarked estimate at binary skip 125 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at125p2l8batch0 : List Branch :=
  [⟨3, false, 0, [(6, 0), (6, 8), (6, 12)], 0x00010c5c0d5c0d5a000000000c5b0c5c000000000c5c0c5b00000c5b0c5c0000000000000d60125e0000115f0000105d00000f5d00000e5c00000d5c00000d5c0d5b000000000d5c0b5d0e5a000000000c5c000000000c5b0d5c0b5d0e590000000000000d5d0d5b00000c5c00000000000000000b5b0c5b0c5c000000000c5b0c5b00000d5d0d5900000c5c0000000000000b5a0c5b0c5c000000000c5a0c5b00000b5b00000000000000000b5b0c5c0d580d590000000000000b5a0c5c0c5b0000000000000b5b0b5b00000b5b0c5c0c5a00000000000000000d5d0d5c00000d5c0d5c000000000c5c0d5c0d5b0000000000000c5b0c5a00000b5b000000000b5b0c5c0c5a000000000d5a0d5c00000c5b00000b5b0000000000000000000000000001000100000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at125p2l8batch0Ok : proved 125 794 2 8 at125p2l8batch0 := by
  apply History.verify_sound (p := prefix2p8u125) prefix2p8u125Eq
  · decide +kernel
  · exact ⟨⟨(Cell.halves (i := 2) (l := 8) at125p4l9a6r0 at125p5l9a6r0), ⟨(Cell.halves (i := 2) (l := 8) at125p4l9a6r8 at125p5l9a6r8), ⟨(Cell.halves (i := 2) (l := 8) at125p4l9a6r12 at125p5l9a6r12), True.intro⟩⟩⟩, True.intro⟩

theorem at125p2l8a4r0 : Cell 125 794 2 8 4 false 0 :=
  at125p2l8batch0Ok.1

private def at125p2l8batch1 : List Branch :=
  [⟨3, false, 2, [(7, 18), (7, 10), (6, 6)], 0x0c5c0d5b0d5c000000000c5b0c5c000000000c5c0c5b00000b5c000000000c5a0c5c00000c5c0c5b000000000c5b0c5a00000c5c0c5b00000000000000000c580c5c00000b5b00000c5b0c5c00000d580d5c00000c5b0000000000000b5b0b5b00000c5c0c5a00000b5b00000000000000000d5a0d5c00000d5b0d5c000000000c5b0c5c000000000c5b0c5c00000d5c0d5900000c5c0000000000000c5d0e5a00000d5c00000c5b00000c5c0c5b000000000c5c0c5a00000c5c0c5b00000000000000000c5a0c5c00000c5b0c5b000000000c5b0c5c00000b5b000000000b5b0d590d5c00000c5c000000000c5c0c5a00000b5b00000000000000000000000100000d5c0d5a00000d5c0d5c000000000c5c0d5b0d5c0000000000000c5b0c5c00000c5c0c5b0000000000000e5f115e0000105800000f5c00000e5d00000d5d00000d5c0d5b000000000d5c0d5a00000c5c000000000c5b0c5c00000c5b0c5c00000000000000000b5b0b5b00000d5d0b5d0e58000000000c5c00000b5b000000000b5b0c5c0c5a000000000c5c0c5b00000c5a0c5b000000000000000000000001000000010b5b0c5b0c5a000000000b5b0c590c5c0000000000000b5a0b5b00000c5b0c5a00000b5b0000000000000e5c0d5d00000d5d00000d5a0d5c000000000c5c0c5e0f5b00000c5d00000d5c0000000000000b5b0c5c0d5c0d5900000000000000000b5b0b5b00000d5a0d5d00000c5c00000c5b0c5b00000000000000000000000000000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at125p2l8batch1Ok : proved 125 794 2 8 at125p2l8batch1 := by
  apply History.verify_sound (p := prefix2p8u125) prefix2p8u125Eq
  · decide +kernel
  · exact ⟨⟨(Cell.halves (i := 2) (l := 8) at125p4l9a7r18 at125p5l9a7r18), ⟨(Cell.halves (i := 2) (l := 8) at125p4l9a7r10 at125p5l9a7r10), ⟨(Cell.halves (i := 2) (l := 8) at125p4l9a6r6 at125p5l9a6r6), True.intro⟩⟩⟩, True.intro⟩

theorem at125p2l8a4r2 : Cell 125 794 2 8 4 false 2 :=
  at125p2l8batch1Ok.1

private def at125p2l8batch2 : List Branch :=
  [⟨2, false, 1, [(6, 1), (6, 9), (18, 65461), (6, 13), (6, 3), (6, 11), (11, 311), (18, 65463), (6, 15)], 0x00010c5b0c5c00000c5c0d5c0d5a0000000000000c5b0c5a00000c5b0c5c000000000000000112600000115c0000105e00000f5e00000e5d00000d5c00000d5b0d5c000000000c5c0c5b0000000000010c5c0c5b00000000000000000c5c0d5c0d58000000000b5b00000c5b0c5c00000c5a0c5c0000000000000b5b0b5b00000c5b0c5b00000c5c0c5a000000000000000000000d590d5c00000c5b00000c5c0c5b000000000c5a0c5c00000c5b0c5c0000000000000c5c0c5a00000c5b0c5b000000000b5b0b5b0000000000000c5c0d5b0d5c000000000c5c0d5c0d5a0000000000000b5b0c5b0c5a0000000000000b5b0b5c00000c5c0c5b00000c5c0c5b0000000000000000000000000000000100010000000000010c5b0d5a0d5c000000000c5c0c5b000000000c5b0c5c00000d5a0d5c00000c5c000000000000000112600000115e0000105d00000f5c00000e5d00000d5b00000d5c0d5c000000000c5c0c5b000000000c5c0c5b00000e580c5d00000d5c00000c5c00000000000000000b5b0c5c0c5b000000000c5b0c5c00000c5a0c5c0000000000000b5b0c590c5b000000000c5c0c5b00000c5a0c5c000000000000000000000c5a0c5b00000b5b00000b5b0b5c000000000b5b0c5b0c5a000000000b5b0c5c0c5a00000000000000000d5c0d5c00000d5c0c5d0e5b0000000000000d5b0d5c00000d5c0d5c0000000000000b5b0c5c0c5a0000000000000b5b0c5c0c5a000000000c5b0c5c00000c5c0d590d5c0000000000000000000000000000000000010001000000000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at125p2l8batch2Ok : proved 125 794 2 8 at125p2l8batch2 := by
  apply History.verify_sound (p := prefix2p8u125) prefix2p8u125Eq
  · decide +kernel
  · exact ⟨⟨(Cell.halves (i := 2) (l := 8) at125p4l9a6r1 at125p5l9a6r1), ⟨(Cell.halves (i := 2) (l := 8) at125p4l9a6r9 at125p5l9a6r9), ⟨(Cell.halves (i := 2) (l := 8) at125p4l9a18r65461 at125p5l9a18r65461), ⟨(Cell.halves (i := 2) (l := 8) at125p4l9a6r13 at125p5l9a6r13), ⟨(Cell.halves (i := 2) (l := 8) at125p4l9a6r3 at125p5l9a6r3), ⟨(Cell.halves (i := 2) (l := 8) at125p4l9a6r11 at125p5l9a6r11), ⟨(Cell.halves (i := 2) (l := 8) at125p4l9a11r311 at125p5l9a11r311), ⟨(Cell.halves (i := 2) (l := 8) at125p4l9a18r65463 at125p5l9a18r65463), ⟨(Cell.halves (i := 2) (l := 8) at125p4l9a6r15 at125p5l9a6r15), True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩, True.intro⟩

theorem at125p2l8a3r1 : Cell 125 794 2 8 3 false 1 :=
  at125p2l8batch2Ok.1

private def at125p2l8batch3 : List Branch :=
  [⟨2, true, 0, [(6, 8), (6, 4), (6, 12), (6, 2), (6, 10), (6, 6), (6, 14)], 0x000100010000000100010000000000010001000000010c5b0d5c0d5b000000000c5a0c5c000000000c5b0c5c00000c5b0c5c0000000000000e5d0e5d0f5a000000000d5c00000d5b0d5c000000000d5b0d5d00000c5c000000000c5b0c5c00000e590c5d00000d5c00000c5c00000000000000000c5a0c5b00000c5c0c5b000000000c5c0d5c0d59000000000b5b000000000b5b0c5c0d5a0d5c0000000000000c5c0c5b00000b5b00000000000000000b5b0c5b0c59000000000c5a0c5c00000c5c0c5b0000000000000b5b0b5b00000b5b0c5c0c5a00000000000000000e5c0d5d00000d5c00000c5d00000d5c0d5b00000d5c0d5b0000000000000c5c0c5b00000c5b0c5c0000000000000c5c0c5b00000c5a0c5c000000000c5c0d5a0d5c000000000d5b0d5c00000c5c000000000000000000000000000000000000⟩,
   ⟨2, true, 1, [(6, 1), (6, 9), (6, 5), (6, 13), (6, 3), (12, 715), (11, 283), (18, 65467), (6, 7), (6, 15)], 0x0001000100000c5c0d5c0c5d0e5b0000000000000c5b0c5c000000000c5b0c5b00000c5c0c5d0000000000000001125800000e5f00000f5e00000f5d00000e5b00000d5d00000c5c00000d5c0e5a0c5d000000000d5b0d5c0000000000000c5c0c5b00000c5a0c5c00000000000000000b5b0b5b00000d5c0d5a00000c5c00000c5b0c5c0000000000000c5c0d5a0d5c000000000b5b000000010c5c0c5b000000000000000000000c5a0c5c00000c5b0c5b000000000c5c0d5c0d5b000000000c5b0c5c0000000000000c5b0d5a0d5c000000000c5c0c5b000000000c5b0c5c00000d5c0d5900000c5c00000000000000000c5c0c5b000000010c5c000000000c5a0c5b00000b5b000000000c5b0c5c00000c5b0c5c000000000c5c0d5a0d5c000000000c5b0c5c00000000000000000000000000010000000000010001000000010001000000000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at125p2l8batch3Ok : proved 125 794 2 8 at125p2l8batch3 := by
  apply History.verify_sound (p := prefix2p8u125) prefix2p8u125Eq
  · decide +kernel
  · exact ⟨⟨(Cell.halves (i := 2) (l := 8) at125p4l9m6r8 at125p5l9m6r8), ⟨(Cell.halves (i := 2) (l := 8) at125p4l9m6r4 at125p5l9m6r4), ⟨(Cell.halves (i := 2) (l := 8) at125p4l9m6r12 at125p5l9m6r12), ⟨(Cell.halves (i := 2) (l := 8) at125p4l9m6r2 at125p5l9m6r2), ⟨(Cell.halves (i := 2) (l := 8) at125p4l9m6r10 at125p5l9m6r10), ⟨(Cell.halves (i := 2) (l := 8) at125p4l9m6r6 at125p5l9m6r6), ⟨(Cell.halves (i := 2) (l := 8) at125p4l9m6r14 at125p5l9m6r14), True.intro⟩⟩⟩⟩⟩⟩⟩, ⟨⟨(Cell.halves (i := 2) (l := 8) at125p4l9m6r1 at125p5l9m6r1), ⟨(Cell.halves (i := 2) (l := 8) at125p4l9m6r9 at125p5l9m6r9), ⟨(Cell.halves (i := 2) (l := 8) at125p4l9m6r5 at125p5l9m6r5), ⟨(Cell.halves (i := 2) (l := 8) at125p4l9m6r13 at125p5l9m6r13), ⟨(Cell.halves (i := 2) (l := 8) at125p4l9m6r3 at125p5l9m6r3), ⟨(Cell.halves (i := 2) (l := 8) at125p4l9m12r715 at125p5l9m12r715), ⟨(Cell.halves (i := 2) (l := 8) at125p4l9m11r283 at125p5l9m11r283), ⟨(Cell.halves (i := 2) (l := 8) at125p4l9m18r65467 at125p5l9m18r65467), ⟨(Cell.halves (i := 2) (l := 8) at125p4l9m6r7 at125p5l9m6r7), ⟨(Cell.halves (i := 2) (l := 8) at125p4l9m6r15 at125p5l9m6r15), True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, True.intro⟩⟩

theorem at125p2l8m3r0 : Cell 125 794 2 8 3 true 0 :=
  at125p2l8batch3Ok.1

theorem at125p2l8m3r1 : Cell 125 794 2 8 3 true 1 :=
  at125p2l8batch3Ok.2.1

theorem at125p2l8a3r0 : Cell 125 794 2 8 3 false 0 :=
  Cell.split (by decide) at125p2l8a4r0 at125p2l8a4r2

theorem at125p2l8 : Sector 125 794 2 8 :=
  roots at125p2l8a3r0 at125p2l8a3r1 at125p2l8m3r0 at125p2l8m3r1

private def at125p6l9batch0 : List Branch :=
  [⟨17, false, 65464, [], 0x0c5e⟩,
   ⟨17, false, 65462, [], 0x0b60⟩,
   ⟨17, false, 65463, [], 0x0c60⟩,
   ⟨17, true, 65464, [], 0x0c60⟩,
   ⟨17, true, 65460, [], 0x0b60⟩,
   ⟨17, true, 65462, [], 0x0c60⟩,
   ⟨17, true, 65463, [], 0x0d5f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at125p6l9batch0Ok : proved 125 794 6 9 at125p6l9batch0 := by
  apply History.verify_sound (p := prefix6p9u125) prefix6p9u125Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at125p6l9a18r65464 : Cell 125 794 6 9 18 false 65464 :=
  at125p6l9batch0Ok.1

theorem at125p6l9a18r65462 : Cell 125 794 6 9 18 false 65462 :=
  at125p6l9batch0Ok.2.1

theorem at125p6l9a18r65463 : Cell 125 794 6 9 18 false 65463 :=
  at125p6l9batch0Ok.2.2.1

theorem at125p6l9m18r65464 : Cell 125 794 6 9 18 true 65464 :=
  at125p6l9batch0Ok.2.2.2.1

theorem at125p6l9m18r65460 : Cell 125 794 6 9 18 true 65460 :=
  at125p6l9batch0Ok.2.2.2.2.1

theorem at125p6l9m18r65462 : Cell 125 794 6 9 18 true 65462 :=
  at125p6l9batch0Ok.2.2.2.2.2.1

theorem at125p6l9m18r65463 : Cell 125 794 6 9 18 true 65463 :=
  at125p6l9batch0Ok.2.2.2.2.2.2.1

private def at125p14l10batch0 : List Branch :=
  [⟨17, false, 65462, [], 0x0a61⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at125p14l10batch0Ok : proved 125 794 14 10 at125p14l10batch0 := by
  apply History.verify_sound (p := prefix14p10u125) prefix14p10u125Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at125p14l10a18r65462 : Cell 125 794 14 10 18 false 65462 :=
  at125p14l10batch0Ok.1

private def at125p15l10batch0 : List Branch :=
  [⟨17, false, 65462, [], 0x0c5c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at125p15l10batch0Ok : proved 125 794 15 10 at125p15l10batch0 := by
  apply History.verify_sound (p := prefix15p10u125) prefix15p10u125Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at125p15l10a18r65462 : Cell 125 794 15 10 18 false 65462 :=
  at125p15l10batch0Ok.1

private def at125p7l9batch0 : List Branch :=
  [⟨17, false, 65464, [], 0x0b60⟩,
   ⟨17, false, 65463, [], 0x0c5e⟩,
   ⟨17, true, 65464, [], 0x0d5f⟩,
   ⟨17, true, 65460, [], 0x0c5e⟩,
   ⟨17, true, 65462, [], 0x0c60⟩,
   ⟨17, true, 65463, [], 0x0c60⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at125p7l9batch0Ok : proved 125 794 7 9 at125p7l9batch0 := by
  apply History.verify_sound (p := prefix7p9u125) prefix7p9u125Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at125p7l9a18r65464 : Cell 125 794 7 9 18 false 65464 :=
  at125p7l9batch0Ok.1

theorem at125p7l9a18r65463 : Cell 125 794 7 9 18 false 65463 :=
  at125p7l9batch0Ok.2.1

theorem at125p7l9m18r65464 : Cell 125 794 7 9 18 true 65464 :=
  at125p7l9batch0Ok.2.2.1

theorem at125p7l9m18r65460 : Cell 125 794 7 9 18 true 65460 :=
  at125p7l9batch0Ok.2.2.2.1

theorem at125p7l9m18r65462 : Cell 125 794 7 9 18 true 65462 :=
  at125p7l9batch0Ok.2.2.2.2.1

theorem at125p7l9m18r65463 : Cell 125 794 7 9 18 true 65463 :=
  at125p7l9batch0Ok.2.2.2.2.2.1

theorem at125p7l9a18r65462 : Cell 125 794 7 9 18 false 65462 :=
  (Cell.halves (i := 7) (l := 9) at125p14l10a18r65462 at125p15l10a18r65462)

end CollatzLocal.Narrow.TwinClaim
end
