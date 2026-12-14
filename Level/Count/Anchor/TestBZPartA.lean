module

public import Level.Count.Estimate.TwinClaimGroup

/-! # The unmarked estimate at binary skip 77 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at77p0l11batch0 : List Branch :=
  [⟨2, false, 0, [], 0x3c3e3c00003c3e3c0000003c3c3d00003c3e3c000000003c3e3c00003d3d3c0000003d3e3d00003e3d000000003c3d003c3e3c0000003e3c3d00003e3d0000003c3e3c00003d3d3c0000003c3e3c00003e3c003c0000000000⟩,
   ⟨2, false, 1, [], 0x3c3e003c3e3c0000003c3c3d00003c3e3c000000003c3d003c3e00003c3d3e00003d3e000000003c3e003c3f3c003c003c003c0000003c3e003c3d0000003c3e3c00003d3d3c0000003c3e3d00003e3d0000000000⟩,
   ⟨2, true, 0, [], 0x3e3e3c00003d3e3c003c0000003c3e003d3e3c000000003c3e3c00003e3d3c003c0000003d3e3e00003d3e000000003c3d3c00003d3f3c003c003c0000003c3e003d3d0000003d3d3e00003d3e3e0000003e3e3c003d00003d3e003d0000000000⟩,
   ⟨2, true, 1, [], 0x3e3d3c00003e3e3c003d0000003c3d3d00003d3e3d000000003c3e003d3e3c0000003d3e3e00003d3d000000003d3e3c00003e3e3c003c0000003c3c3e00003c3c003d0000003c3e3d00003e3e3c003e0000003e3e3c003e00003c3e003d0000000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at77p0l11batch0Ok : proved 77 644 0 11 at77p0l11batch0 := by
  apply verify_sound (p := (warm 0 11 77)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at77p0l11a3r0 : Cell 77 644 0 11 3 false 0 :=
  at77p0l11batch0Ok.1

theorem at77p0l11a3r1 : Cell 77 644 0 11 3 false 1 :=
  at77p0l11batch0Ok.2.1

theorem at77p0l11m3r0 : Cell 77 644 0 11 3 true 0 :=
  at77p0l11batch0Ok.2.2.1

theorem at77p0l11m3r1 : Cell 77 644 0 11 3 true 1 :=
  at77p0l11batch0Ok.2.2.2.1

theorem at77p0l11 : Sector 77 644 0 11 :=
  roots at77p0l11a3r0 at77p0l11a3r1 at77p0l11m3r0 at77p0l11m3r1

private def at77p1l11batch0 : List Branch :=
  [⟨2, false, 0, [], 0x3c3c003c3d3c0000003d3c3c0000003d3c3c00003c3d003c3c000000003d3c3d00003c3c003d00003c3c003c3c00003c3d3c00003d00000000⟩,
   ⟨2, false, 1, [], 0x3c3c003c3d3c0000003d3c3c0000003c3c003c3d00003c3c3c00003d0000003c3c003c3d00003d3c3c0000003c3c003c3c00003c3c3c00003d00000000⟩,
   ⟨2, true, 0, [], 0x3c3c003c3e3c003c0000003d3c3c0000003c3c003c3c3c003c0000003c3c3c00003c3c000000003d3c3d3c0000003c3d003c3c0000003c3c3c00003c3c00003c3d3c00003d00000000⟩,
   ⟨2, true, 1, [], 0x3c3c003c3d3c0000003c3e003c3c0000003c3c003c3c3c003c0000003c3d003d0000003c3c003c3f3c003c003c0000003d3c3c0000003c3c3c00003c3d00003c3e3c00003d00000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at77p1l11batch0Ok : proved 77 644 1 11 at77p1l11batch0 := by
  apply verify_sound (p := (warm 1 11 77)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at77p1l11a3r0 : Cell 77 644 1 11 3 false 0 :=
  at77p1l11batch0Ok.1

theorem at77p1l11a3r1 : Cell 77 644 1 11 3 false 1 :=
  at77p1l11batch0Ok.2.1

theorem at77p1l11m3r0 : Cell 77 644 1 11 3 true 0 :=
  at77p1l11batch0Ok.2.2.1

theorem at77p1l11m3r1 : Cell 77 644 1 11 3 true 1 :=
  at77p1l11batch0Ok.2.2.2.1

theorem at77p1l11 : Sector 77 644 1 11 :=
  roots at77p1l11a3r0 at77p1l11a3r1 at77p1l11m3r0 at77p1l11m3r1

private def at77p1l10batch0 : List Branch :=
  [⟨2, false, 0, [], 0x3b3c3b00003b3f3b003b003b003b0000003c3b3c00003d3c3b000000003b3c3b00003d3c3b0000003b3b003d3c00003d3c000000003b3c3b00003b3d3b0000003b3b3b3b0000003c3c0000003b3d3b00003d3c3b0000003b3d3b003b00003b3b003b0000000000⟩,
   ⟨2, false, 1, [], 0x3b3d3b00003c3d3b003b0000003b3b3c00003d3c3b000000003b3c3b00003b3b003d3b003b0000003c3e3d00003c3c000000003b3c3b00003b3d3b0000003b3b3c00003d3b3b000000003b3d003c3d3b0000003b3b003d3c00003c3b0000000000⟩,
   ⟨2, true, 0, [], 0x3c3d3b003b00003d3f3b003b003b003b003c0000003b3b3d00003b3b003b3b000000003c3d3b003b00003d3d3c0000003c3d3b003d00003d3c000000003b3d3b00003b3f3b003b003b003d0000003c3d3d00003c3d0000003b3c3d00003b3b003d3c0000003d3f3b003b003b003b003d00003c3b003c0000000000⟩,
   ⟨2, true, 1, [], 0x3d3c3b00003c3f3b003b003b3b00003d0000003b3b3d00003b3b003c3c000000003d3d3b00003c3d3c0000003c3d3d00003c3c000000003b3d3b00003b3e3b003b0000003b3b3d00003d3b3d000000003b3d3b3b0000003c3d3c0000003d3d3b003d00003b3d003c0000000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at77p1l10batch0Ok : proved 77 644 1 10 at77p1l10batch0 := by
  apply verify_sound (p := (warm 1 10 77)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at77p1l10a3r0 : Cell 77 644 1 10 3 false 0 :=
  at77p1l10batch0Ok.1

theorem at77p1l10a3r1 : Cell 77 644 1 10 3 false 1 :=
  at77p1l10batch0Ok.2.1

theorem at77p1l10m3r0 : Cell 77 644 1 10 3 true 0 :=
  at77p1l10batch0Ok.2.2.1

theorem at77p1l10m3r1 : Cell 77 644 1 10 3 true 1 :=
  at77p1l10batch0Ok.2.2.2.1

theorem at77p1l10 : Sector 77 644 1 10 :=
  roots at77p1l10a3r0 at77p1l10a3r1 at77p1l10m3r0 at77p1l10m3r1

end CollatzLocal.Narrow.TwinClaim
end
