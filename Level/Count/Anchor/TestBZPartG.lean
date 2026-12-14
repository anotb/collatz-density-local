module

public import Level.Count.Estimate.TwinClaimGroup
public import Level.Count.Anchor.TestBZPartF

/-! # The unmarked estimate at binary skip 77 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at77p7l8batch0 : List Branch :=
  [⟨10, false, 205, [], 0x39⟩,
   ⟨17, true, 65488, [], 0x41⟩,
   ⟨9, true, 136, [], 0x39⟩,
   ⟨8, true, 4, [], 0x39⟩,
   ⟨9, true, 146, [], 0x39⟩,
   ⟨17, true, 65489, [], 0x40⟩,
   ⟨9, true, 9, [], 0x39⟩,
   ⟨9, true, 133, [], 0x39⟩,
   ⟨8, true, 29, [], 0x39⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at77p7l8batch0Ok : proved 77 644 7 8 at77p7l8batch0 := by
  apply verify_sound (p := (warm 7 8 77)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at77p7l8a11r205 : Cell 77 644 7 8 11 false 205 :=
  at77p7l8batch0Ok.1

theorem at77p7l8m18r65488 : Cell 77 644 7 8 18 true 65488 :=
  at77p7l8batch0Ok.2.1

theorem at77p7l8m10r136 : Cell 77 644 7 8 10 true 136 :=
  at77p7l8batch0Ok.2.2.1

theorem at77p7l8m9r4 : Cell 77 644 7 8 9 true 4 :=
  at77p7l8batch0Ok.2.2.2.1

theorem at77p7l8m10r146 : Cell 77 644 7 8 10 true 146 :=
  at77p7l8batch0Ok.2.2.2.2.1

theorem at77p7l8m18r65489 : Cell 77 644 7 8 18 true 65489 :=
  at77p7l8batch0Ok.2.2.2.2.2.1

theorem at77p7l8m10r9 : Cell 77 644 7 8 10 true 9 :=
  at77p7l8batch0Ok.2.2.2.2.2.2.1

theorem at77p7l8m10r133 : Cell 77 644 7 8 10 true 133 :=
  at77p7l8batch0Ok.2.2.2.2.2.2.2.1

theorem at77p7l8m9r29 : Cell 77 644 7 8 9 true 29 :=
  at77p7l8batch0Ok.2.2.2.2.2.2.2.2.1

private def at77p3l7batch0 : List Branch :=
  [⟨2, false, 0, [], 0x3b393a0039003b00003939003d3b003c003b003a0000003939003b39393a000000003a3b003b3a000000003a3b39390000003a39003a3b000000393b003c39003b003b00003b3a000000003a3b3900003b39003c393900003b0000003939003b393939000000003a3b003a3b000000003a3b393b0000003a3b003b3b39000000003b3d3c003c003c003b00003b3a003a0000000000⟩,
   ⟨2, false, 1, [(11, 205)], 0x3a3c39003b00003a3d3a003d003c003b003b0000003939003b393a0000003b3a003b3b000000003a3c39003900003b3a3b000000393a003c3b00393c0000003b3a003a000000003a393a0039003900003b39003c01003c003b0000003939003a3b00003b3a3b000000003b39003b3a00003b3a003b393900000000393a003d3c003d003c003b003a3b0000003b3c003a0000000000⟩,
   ⟨2, true, 0, [(18, 65488), (10, 136), (9, 4), (10, 146)], 0x3a3b003b39003b00003b3d3c003b003a003b000000393b003c39003c003b3b0000003b3c3900003b3a3b00000000003b39003a390039003b00003b3b393c000000003b3c3a00003e3c003d003d003c003b00013b0000003a3b003b000000003b39003c39003a00003a3b003c3b003b000000393a003d390039003c003c3b0000003b3a003b01000000003939003c3900393b0000003b3a003b013b00000000393b0001410040003f003f003e003d003d003c003b003b3a0000003b393b00003b0000000000⟩,
   ⟨2, true, 1, [(18, 65489), (10, 9), (10, 133), (9, 29)], 0x3b39003b393b00000039393900003f3d003e003e003c003b003a003b000000393b003b3c3b0000003a3b003b3b39390000000000003b3c39003a00003b3a003b3a003b0000003a3b003d39003c003b003b3c0000003b39003b003b3a390000000000003a39003b39000100003b3a003d3b003d003c003c003b3a000000003b3b3b003a3c0000003b3a3c00003b013900000000003a3c3900393a0000003a3b003b3901000000003c3b00013e0040003f003e003d003e003c003c003b003b3a0000003a39003b00393a000000000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at77p3l7batch0Ok : proved 77 644 3 7 at77p3l7batch0 := by
  apply verify_sound (p := (warm 3 7 77)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨⟨(Cell.halves (i := 3) (l := 7) at77p6l8a11r205 at77p7l8a11r205), True.intro⟩, ⟨⟨(Cell.halves (i := 3) (l := 7) at77p6l8m18r65488 at77p7l8m18r65488), ⟨(Cell.halves (i := 3) (l := 7) at77p6l8m10r136 at77p7l8m10r136), ⟨(Cell.halves (i := 3) (l := 7) at77p6l8m9r4 at77p7l8m9r4), ⟨(Cell.halves (i := 3) (l := 7) at77p6l8m10r146 at77p7l8m10r146), True.intro⟩⟩⟩⟩, ⟨⟨(Cell.halves (i := 3) (l := 7) at77p6l8m18r65489 at77p7l8m18r65489), ⟨(Cell.halves (i := 3) (l := 7) at77p6l8m10r9 at77p7l8m10r9), ⟨(Cell.halves (i := 3) (l := 7) at77p6l8m10r133 at77p7l8m10r133), ⟨(Cell.halves (i := 3) (l := 7) at77p6l8m9r29 at77p7l8m9r29), True.intro⟩⟩⟩⟩, True.intro⟩⟩⟩⟩

theorem at77p3l7a3r0 : Cell 77 644 3 7 3 false 0 :=
  at77p3l7batch0Ok.1

theorem at77p3l7a3r1 : Cell 77 644 3 7 3 false 1 :=
  at77p3l7batch0Ok.2.1

theorem at77p3l7m3r0 : Cell 77 644 3 7 3 true 0 :=
  at77p3l7batch0Ok.2.2.1

theorem at77p3l7m3r1 : Cell 77 644 3 7 3 true 1 :=
  at77p3l7batch0Ok.2.2.2.1

theorem at77p3l7 : Sector 77 644 3 7 :=
  roots at77p3l7a3r0 at77p3l7a3r1 at77p3l7m3r0 at77p3l7m3r1

private def at77p4l7batch0 : List Branch :=
  [⟨2, false, 0, [], 0x3a3a003a3c39003b0000003a3b003a393b00000000383a003b3a0000393e38003800380038003b003b00003b38003a000000003a3b00393a00003a3a3b0000393b00000038383b00003b3a00003a3b3b003a0000393800380000000000⟩,
   ⟨2, false, 1, [], 0x383a003a3b3c0000003a3a00393a000000383b3800003a3a00003838003a3b00003a3900000000393a003a3b3a0000003a3b3900003b3a0000003a3a3b00003b3a00003a3d380038003b003b00003a380000000000⟩,
   ⟨2, true, 0, [], 0x3a3b3900003a3f3b003e003e003d003c003c00390000003a3b3c00003a3a000000393b3a00003a3a0000393b003d3a003c003b003b00003a3a000000003a3a3b0000393b3a0000003b3b3a0000383b003a0000003b3b3a00003b3a3b000000393d3b003c003a003b00003a3b003a0000000000⟩,
   ⟨2, true, 1, [], 0x393a3b00003a3c3b003a0000003a3b3b0000393a3b000000003a3b38003b00003a3b390000003b3d380038003c003b003b00003a3a000000003b3a3b00003b3c3a003b003b0000003a3c38003b00003a3a0000003a393b00003838003a00003a3d3a003d003c003b003b00003a390000000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at77p4l7batch0Ok : proved 77 644 4 7 at77p4l7batch0 := by
  apply verify_sound (p := (warm 4 7 77)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at77p4l7a3r0 : Cell 77 644 4 7 3 false 0 :=
  at77p4l7batch0Ok.1

theorem at77p4l7a3r1 : Cell 77 644 4 7 3 false 1 :=
  at77p4l7batch0Ok.2.1

theorem at77p4l7m3r0 : Cell 77 644 4 7 3 true 0 :=
  at77p4l7batch0Ok.2.2.1

theorem at77p4l7m3r1 : Cell 77 644 4 7 3 true 1 :=
  at77p4l7batch0Ok.2.2.2.1

theorem at77p4l7 : Sector 77 644 4 7 :=
  roots at77p4l7a3r0 at77p4l7a3r1 at77p4l7m3r0 at77p4l7m3r1

end CollatzLocal.Narrow.TwinClaim
end
