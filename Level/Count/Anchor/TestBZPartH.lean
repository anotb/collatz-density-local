module

public import Level.Count.Estimate.TwinClaimGroup

/-! # The unmarked estimate at binary skip 77 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at77p5l7batch0 : List Branch :=
  [⟨2, false, 0, [], 0x383900383a00003a383a000000383a0038390000383b380000383800000000393a00383a003a0000383b003a00383a3800003a00000000⟩,
   ⟨2, false, 1, [], 0x39383a38000000383838380000003a00003a38390000383a0039000000393a003a38380000003839003a00383b3800003900000000⟩,
   ⟨2, true, 0, [], 0x383a00383c3800380038000000383a3b000038390000003838380000383a00003a3b3a0000393800000000383b3800003a0038393b00003a000038383b0000383a0000383b38000039380000000000⟩,
   ⟨2, true, 1, [], 0x383b380000383d383800003800380038000000383b3a0000383a000000383a00383a00003a3b3a0000383800000000383a00383b39000000383a003a0000383a003a00383b3800003a00000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at77p5l7batch0Ok : proved 77 644 5 7 at77p5l7batch0 := by
  apply verify_sound (p := (warm 5 7 77)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at77p5l7a3r0 : Cell 77 644 5 7 3 false 0 :=
  at77p5l7batch0Ok.1

theorem at77p5l7a3r1 : Cell 77 644 5 7 3 false 1 :=
  at77p5l7batch0Ok.2.1

theorem at77p5l7m3r0 : Cell 77 644 5 7 3 true 0 :=
  at77p5l7batch0Ok.2.2.1

theorem at77p5l7m3r1 : Cell 77 644 5 7 3 true 1 :=
  at77p5l7batch0Ok.2.2.2.1

theorem at77p5l7 : Sector 77 644 5 7 :=
  roots at77p5l7a3r0 at77p5l7a3r1 at77p5l7m3r0 at77p5l7m3r1

private def at77p6l7batch0 : List Branch :=
  [⟨2, false, 0, [], 0x38383a0000393a0000383a0038393800003800000038380039380000383900383b3800003800000000⟩,
   ⟨2, false, 1, [], 0x383a003a390000383900383900380000003839003838003800003a39003a3800000000⟩,
   ⟨2, true, 0, [], 0x3a383a0000383a0038380000003a3900383b38003800003a000000393900383a003a00003a3900383b003900000000⟩,
   ⟨2, true, 1, [], 0x3a383a00003a3a0000393a00383b38003800003838000000003838003a00383a003a00003a3900383a38000038380000000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at77p6l7batch0Ok : proved 77 644 6 7 at77p6l7batch0 := by
  apply verify_sound (p := (warm 6 7 77)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at77p6l7a3r0 : Cell 77 644 6 7 3 false 0 :=
  at77p6l7batch0Ok.1

theorem at77p6l7a3r1 : Cell 77 644 6 7 3 false 1 :=
  at77p6l7batch0Ok.2.1

theorem at77p6l7m3r0 : Cell 77 644 6 7 3 true 0 :=
  at77p6l7batch0Ok.2.2.1

theorem at77p6l7m3r1 : Cell 77 644 6 7 3 true 1 :=
  at77p6l7batch0Ok.2.2.2.1

theorem at77p6l7 : Sector 77 644 6 7 :=
  roots at77p6l7a3r0 at77p6l7a3r1 at77p6l7m3r0 at77p6l7m3r1

private def at77p7l7batch0 : List Branch :=
  [⟨2, false, 0, [], 0x38390038380000383800383a0038000000393a003838003a3800000000⟩,
   ⟨2, false, 1, [], 0x38390038380000393a380000003838003900383800393800000000⟩,
   ⟨2, true, 0, [], 0x383a00393800003a383a0038000000383800383a00380000383a003800383a003800000000⟩,
   ⟨2, true, 1, [], 0x3838003a0039390000383800383a003800000038390038383800003800003a38003a3800000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at77p7l7batch0Ok : proved 77 644 7 7 at77p7l7batch0 := by
  apply verify_sound (p := (warm 7 7 77)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at77p7l7a3r0 : Cell 77 644 7 7 3 false 0 :=
  at77p7l7batch0Ok.1

theorem at77p7l7a3r1 : Cell 77 644 7 7 3 false 1 :=
  at77p7l7batch0Ok.2.1

theorem at77p7l7m3r0 : Cell 77 644 7 7 3 true 0 :=
  at77p7l7batch0Ok.2.2.1

theorem at77p7l7m3r1 : Cell 77 644 7 7 3 true 1 :=
  at77p7l7batch0Ok.2.2.2.1

theorem at77p7l7 : Sector 77 644 7 7 :=
  roots at77p7l7a3r0 at77p7l7a3r1 at77p7l7m3r0 at77p7l7m3r1

private def at77p8l7batch0 : List Branch :=
  [⟨2, false, 0, [], 0x3a39003939000038390039383800000000⟩,
   ⟨2, false, 1, [], 0x3939003839000038380039383800000000⟩,
   ⟨2, true, 0, [], 0x38383b38003800000038380000393a38000000393838003800003838003a3800000000⟩,
   ⟨2, true, 1, [], 0x38390038380000393a380000003838003838000039383c380038003800003800000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at77p8l7batch0Ok : proved 77 644 8 7 at77p8l7batch0 := by
  apply verify_sound (p := (warm 8 7 77)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at77p8l7a3r0 : Cell 77 644 8 7 3 false 0 :=
  at77p8l7batch0Ok.1

theorem at77p8l7a3r1 : Cell 77 644 8 7 3 false 1 :=
  at77p8l7batch0Ok.2.1

theorem at77p8l7m3r0 : Cell 77 644 8 7 3 true 0 :=
  at77p8l7batch0Ok.2.2.1

theorem at77p8l7m3r1 : Cell 77 644 8 7 3 true 1 :=
  at77p8l7batch0Ok.2.2.2.1

theorem at77p8l7 : Sector 77 644 8 7 :=
  roots at77p8l7a3r0 at77p8l7a3r1 at77p8l7m3r0 at77p8l7m3r1

end CollatzLocal.Narrow.TwinClaim
end
