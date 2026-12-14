module

public import Level.Count.Estimate.TwinClaimGroup

/-! # The unmarked estimate at binary skip 85 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at85p7l7batch0 : List Branch :=
  [⟨2, false, 0, [], 0x3d3d003d3f00003f3e00003d3d003d3e3d0000003e3f0000003f3d403d0000003f3f00003d3d003d3d00003f3e00000000⟩,
   ⟨2, false, 1, [], 0x3f3d3e00003e3f00003e3d403d0000003d3d003f0000003e3d3f00003f3d3d0000003e3f003f3d3d0000000000⟩,
   ⟨2, true, 0, [], 0x3d3d003d403d0000003d3f003d3d0000003d3f003d3f3d0000003d3d3e00003f0000003f3d403d0000003f3f00003f3d3f00003d3f003d3d0000000000⟩,
   ⟨2, true, 1, [], 0x3f3d403d0000003d3f003f00003d3f003d3f3d0000003d40003f0000003d3d003d403d0000003d3f003f00003d3e003d3f00003d40003d3d0000000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at85p7l7batch0Ok : proved 85 644 7 7 at85p7l7batch0 := by
  apply verify_sound (p := (warm 7 7 85)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at85p7l7a3r0 : Cell 85 644 7 7 3 false 0 :=
  at85p7l7batch0Ok.1

theorem at85p7l7a3r1 : Cell 85 644 7 7 3 false 1 :=
  at85p7l7batch0Ok.2.1

theorem at85p7l7m3r0 : Cell 85 644 7 7 3 true 0 :=
  at85p7l7batch0Ok.2.2.1

theorem at85p7l7m3r1 : Cell 85 644 7 7 3 true 1 :=
  at85p7l7batch0Ok.2.2.2.1

theorem at85p7l7 : Sector 85 644 7 7 :=
  roots at85p7l7a3r0 at85p7l7a3r1 at85p7l7m3r0 at85p7l7m3r1

private def at85p8l7batch0 : List Branch :=
  [⟨2, false, 0, [], 0x3d3d4000003d3d3d0000003d3f003f3f0000003d3f003d3e00003d3e003e3d00000000⟩,
   ⟨2, false, 1, [], 0x3d3d3d00003d3d00003d3d3f00003d3e0000003d3d3f00003d3f00003d3e003e3d00000000⟩,
   ⟨2, true, 0, [], 0x3e3d3f0000403f00003f3d403d0000003f3e0000003e3d413d003d003d0000003f3e00003e3f003d3d3d00003f00000000⟩,
   ⟨2, true, 1, [], 0x3d3d3f00003e3d3d0000003f3f003f3e0000003f3d3f00003f3e00003f3d413d003d0000003d3e003e00000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at85p8l7batch0Ok : proved 85 644 8 7 at85p8l7batch0 := by
  apply verify_sound (p := (warm 8 7 85)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at85p8l7a3r0 : Cell 85 644 8 7 3 false 0 :=
  at85p8l7batch0Ok.1

theorem at85p8l7a3r1 : Cell 85 644 8 7 3 false 1 :=
  at85p8l7batch0Ok.2.1

theorem at85p8l7m3r0 : Cell 85 644 8 7 3 true 0 :=
  at85p8l7batch0Ok.2.2.1

theorem at85p8l7m3r1 : Cell 85 644 8 7 3 true 1 :=
  at85p8l7batch0Ok.2.2.2.1

theorem at85p8l7 : Sector 85 644 8 7 :=
  roots at85p8l7a3r0 at85p8l7a3r1 at85p8l7m3r0 at85p8l7m3r1

private def at85p9l7batch0 : List Branch :=
  [⟨2, false, 0, [], 0x3d3f003d3d00003d3d3d00003d3d0000003d3e003d3d00003d3d003f000000⟩,
   ⟨2, false, 1, [], 0x3d3f003d3d00003d3f003d3d0000003d3f003d3d00003d3d003d3d00000000⟩,
   ⟨2, true, 0, [], 0x3d3d403d0000003f3d00003e3f003d3f003d0000003d3f003d3d00003d40003d3f003d00000000⟩,
   ⟨2, true, 1, [], 0x3d3d3d3d0000003f3d00003d3d3e00003e3d0000003d3d403d0000003d3d00003d3f003f3d00000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at85p9l7batch0Ok : proved 85 644 9 7 at85p9l7batch0 := by
  apply verify_sound (p := (warm 9 7 85)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at85p9l7a3r0 : Cell 85 644 9 7 3 false 0 :=
  at85p9l7batch0Ok.1

theorem at85p9l7a3r1 : Cell 85 644 9 7 3 false 1 :=
  at85p9l7batch0Ok.2.1

theorem at85p9l7m3r0 : Cell 85 644 9 7 3 true 0 :=
  at85p9l7batch0Ok.2.2.1

theorem at85p9l7m3r1 : Cell 85 644 9 7 3 true 1 :=
  at85p9l7batch0Ok.2.2.2.1

theorem at85p9l7 : Sector 85 644 9 7 :=
  roots at85p9l7a3r0 at85p9l7a3r1 at85p9l7m3r0 at85p9l7m3r1

end CollatzLocal.Narrow.TwinClaim
end
