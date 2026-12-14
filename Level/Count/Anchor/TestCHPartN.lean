module

public import Level.Count.Estimate.TwinClaimGroup

/-! # The unmarked estimate at binary skip 85 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at85p5l6batch0 : List Branch :=
  [⟨2, false, 0, [], 0x3d3d003d3f3d0000003d3d3d00003d3f0000003d3e003d3f3d0000003d3f003d3f000000003d3e003d4000003d3f003d3f0000003d3f003d3d3d0000003d3d3d00003d3d0000000000⟩,
   ⟨2, false, 1, [], 0x3d3d003d3f3d0000003d3e003d3e0000003d3d3d00003d423d003d003d003d003d0000003d3e003d3f000000003f3d403d003d0000003d3e003d3f0000003d3d003d3d3d003d0000003d3d3d00003d3d0000000000⟩,
   ⟨2, true, 0, [], 0x3d3e003e403d003f0000003d3d3d00003d3d3d000000003d3f003d403d0000003d3e3f00003d3f000000003d3f003d403d003d0000003d3d4000003d3d3d000000003d3f3d00003d3f00003f3e3d003f00003f3d3d000000000000⟩,
   ⟨2, true, 1, [], 0x3d3d3d00003e403d003f0000003d3f003d3f0000003d3f003d403d003d003d0000003d3f3f00003d3d3d00000000003d3f003f403d003d0000003d3d3d00003d3d3d000000003d403d00003d3f3d0000003d3f3e00003e3f0000000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at85p5l6batch0Ok : proved 85 644 5 6 at85p5l6batch0 := by
  apply verify_sound (p := (warm 5 6 85)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at85p5l6a3r0 : Cell 85 644 5 6 3 false 0 :=
  at85p5l6batch0Ok.1

theorem at85p5l6a3r1 : Cell 85 644 5 6 3 false 1 :=
  at85p5l6batch0Ok.2.1

theorem at85p5l6m3r0 : Cell 85 644 5 6 3 true 0 :=
  at85p5l6batch0Ok.2.2.1

theorem at85p5l6m3r1 : Cell 85 644 5 6 3 true 1 :=
  at85p5l6batch0Ok.2.2.2.1

theorem at85p5l6 : Sector 85 644 5 6 :=
  roots at85p5l6a3r0 at85p5l6a3r1 at85p5l6m3r0 at85p5l6m3r1

end CollatzLocal.Narrow.TwinClaim
end
