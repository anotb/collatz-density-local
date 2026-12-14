module

public import Level.Count.Estimate.TwinClaimGroup

/-! # The unmarked estimate at binary skip 77 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at77p9l7batch0 : List Branch :=
  [⟨2, false, 0, [], 0x383800383900003838003839000000⟩,
   ⟨2, false, 1, [], 0x383800383800003838003838000000⟩,
   ⟨2, true, 0, [], 0x393900383938000000383900383800383800000000⟩,
   ⟨2, true, 1, [], 0x38380039003838380038000000393900383800393800000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at77p9l7batch0Ok : proved 77 644 9 7 at77p9l7batch0 := by
  apply verify_sound (p := (warm 9 7 77)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at77p9l7a3r0 : Cell 77 644 9 7 3 false 0 :=
  at77p9l7batch0Ok.1

theorem at77p9l7a3r1 : Cell 77 644 9 7 3 false 1 :=
  at77p9l7batch0Ok.2.1

theorem at77p9l7m3r0 : Cell 77 644 9 7 3 true 0 :=
  at77p9l7batch0Ok.2.2.1

theorem at77p9l7m3r1 : Cell 77 644 9 7 3 true 1 :=
  at77p9l7batch0Ok.2.2.2.1

theorem at77p9l7 : Sector 77 644 9 7 :=
  roots at77p9l7a3r0 at77p9l7a3r1 at77p9l7m3r0 at77p9l7m3r1

private def at77p5l6batch0 : List Branch :=
  [⟨2, false, 0, [], 0x38383838000000383800003838003900383a0038000000383800383800380000383900383a003800000000⟩,
   ⟨2, false, 1, [], 0x3838390000383800390000383800383a003800000038380038380038000038380039003a3800000000⟩,
   ⟨2, true, 0, [], 0x383800383a380000003839003838000000393900383a38000039000000393900383a00380000383a003900383a003900000000⟩,
   ⟨2, true, 1, [], 0x39383b380038000000383838000038380000003938380000383a0039000000383800390038390038380000003839003900383a3800003a00000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at77p5l6batch0Ok : proved 77 644 5 6 at77p5l6batch0 := by
  apply verify_sound (p := (warm 5 6 77)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at77p5l6a3r0 : Cell 77 644 5 6 3 false 0 :=
  at77p5l6batch0Ok.1

theorem at77p5l6a3r1 : Cell 77 644 5 6 3 false 1 :=
  at77p5l6batch0Ok.2.1

theorem at77p5l6m3r0 : Cell 77 644 5 6 3 true 0 :=
  at77p5l6batch0Ok.2.2.1

theorem at77p5l6m3r1 : Cell 77 644 5 6 3 true 1 :=
  at77p5l6batch0Ok.2.2.2.1

theorem at77p5l6 : Sector 77 644 5 6 :=
  roots at77p5l6a3r0 at77p5l6a3r1 at77p5l6m3r0 at77p5l6m3r1

end CollatzLocal.Narrow.TwinClaim
end
