module

public import Level.Count.Estimate.TwinClaimGroup

/-! # The unmarked estimate at binary skip 77 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at77p2l9batch0 : List Branch :=
  [⟨2, false, 0, [], 0x3a3c003b3e3a003d003b0000003b3c003c3b3c000000003b3c003b3c3a0000003a3a003c3a003c00003c3b000000003c3b3a00003a3a003c3b003c0000003b3d3c00003b3c0000003a3c3c00003c3b3c0000003b3d3b003c00003c3a3a000000000000⟩,
   ⟨2, false, 1, [], 0x3b3b3c00003a3a003d3a003c0000003c3c3b00003c3b3c000000003c3b3a00003c3c00003a3a003c3b00003c3b000000003a3c3a00003b3d3c003c0000003c3c3a3d0000003b3b3c000000003c3c3a00003c3b3a0000003a3a003d3a003c00003c3b003c0000000000⟩,
   ⟨2, true, 0, [], 0x3b3c3b00003c3e3d003c003a3a000000003c3b3c00003c3b3c000000003c3c3a3a0000003b3c3b0000003c3d3b003c00003b3c003c000000003c3c3c00003b3d3c003d003b0000003a3c003c3c00003c3c3b000000003c3b3c00003a3a003b3c0000003b3c003e3d003a3a3a0000003c00003b3c003c0000000000⟩,
   ⟨2, true, 1, [], 0x3c3d3a003c00003c3e3d003c003b0000003b3c3c00003a3a003b3c000000003b3c3a003c00003c3d3c003d003b0000003a3c003c3a003c00003c3c000000003c3c3b00003b3e3f3a3a3a000000003d003d003c0000003b3c3c00003b3d3c000000003b3d3a003c00003a3a003c00003c3e3d003b003c00003c3b0000000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at77p2l9batch0Ok : proved 77 644 2 9 at77p2l9batch0 := by
  apply verify_sound (p := (warm 2 9 77)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at77p2l9a3r0 : Cell 77 644 2 9 3 false 0 :=
  at77p2l9batch0Ok.1

theorem at77p2l9a3r1 : Cell 77 644 2 9 3 false 1 :=
  at77p2l9batch0Ok.2.1

theorem at77p2l9m3r0 : Cell 77 644 2 9 3 true 0 :=
  at77p2l9batch0Ok.2.2.1

theorem at77p2l9m3r1 : Cell 77 644 2 9 3 true 1 :=
  at77p2l9batch0Ok.2.2.2.1

theorem at77p2l9 : Sector 77 644 2 9 :=
  roots at77p2l9a3r0 at77p2l9a3r1 at77p2l9m3r0 at77p2l9m3r1

private def at77p3l9batch0 : List Branch :=
  [⟨2, false, 0, [], 0x3a3b003a3c3a0000003a3a3c00003a3c0000003a3b003a3c00003a3c3a003a00003c0000003a3c003a3c3a0000003a3a3b00003a3a3a000000003a3c003a3c00003a3c3a003a00003b3a0000000000⟩,
   ⟨2, false, 1, [], 0x3a3c003a3c3a003a0000003a3a3c00003a3c0000003a3c003a3b00003a3b3a00003a3a000000003a3c003a3d3a003a003a0000003a3a3c00003a3c0000003a3b003a3a3a0000003a3c3a00003b3a0000000000⟩,
   ⟨2, true, 0, [], 0x3a3c003a3f3c003a003a003a003a003a0000003a3a3b00003a3c0000003a3b3a00003a3c00003b3c3a3a0000003b3a000000003a3b003a3d3a003a0000003c3b3c00003a3a003b0000003a3a3a00003a3c00003b3d3a003a003a00003a3a003a0000000000⟩,
   ⟨2, true, 1, [], 0x3a3c003a3d3a003a003a0000003a3a3d00003a3c0000003a3c003b3c3c0000003c3c3a3a0000003b3b000000003a3c003a3d3a003a0000003a3c3b00003b3c0000003a3c3a00003a3b00003b3d3a003a003c00003a3a003a0000000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at77p3l9batch0Ok : proved 77 644 3 9 at77p3l9batch0 := by
  apply verify_sound (p := (warm 3 9 77)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at77p3l9a3r0 : Cell 77 644 3 9 3 false 0 :=
  at77p3l9batch0Ok.1

theorem at77p3l9a3r1 : Cell 77 644 3 9 3 false 1 :=
  at77p3l9batch0Ok.2.1

theorem at77p3l9m3r0 : Cell 77 644 3 9 3 true 0 :=
  at77p3l9batch0Ok.2.2.1

theorem at77p3l9m3r1 : Cell 77 644 3 9 3 true 1 :=
  at77p3l9batch0Ok.2.2.2.1

theorem at77p3l9 : Sector 77 644 3 9 :=
  roots at77p3l9a3r0 at77p3l9a3r1 at77p3l9m3r0 at77p3l9m3r1

private def at77p8l10batch0 : List Branch :=
  [⟨17, true, 65487, [], 0x443d004300⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at77p8l10batch0Ok : proved 77 644 8 10 at77p8l10batch0 := by
  apply verify_sound (p := (warm 8 10 77)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at77p8l10m18r65487 : Cell 77 644 8 10 18 true 65487 :=
  at77p8l10batch0Ok.1

private def at77p9l10batch0 : List Branch :=
  [⟨17, true, 65487, [], 0x43⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at77p9l10batch0Ok : proved 77 644 9 10 at77p9l10batch0 := by
  apply verify_sound (p := (warm 9 10 77)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at77p9l10m18r65487 : Cell 77 644 9 10 18 true 65487 :=
  at77p9l10batch0Ok.1

end CollatzLocal.Narrow.TwinClaim
end
