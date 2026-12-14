module

public import Level.Count.Estimate.TwinClaimGroup

/-! # The unmarked estimate at binary skip 93 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at93p9l7batch0 : List Branch :=
  [⟨2, false, 0, [], 0x4443004442440000004442440000424200440000004342430000454400004342440000434400000000⟩,
   ⟨2, false, 1, [], 0x4443004242004244000000444245000044424200000000444243000043424400000043424400004442420000000000⟩,
   ⟨2, true, 0, [], 0x4442424200000044424500000042420042454200000042424200004400000042420042454200000042440042450000004242420000424442000000424242000042440000000000⟩,
   ⟨2, true, 1, [], 0x444244000044424642004200420000000042420042444200000042440042450000000044424242000000444245420000000042420042444200000042450042440000000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at93p9l7batch0Ok : proved 93 644 9 7 at93p9l7batch0 := by
  apply verify_sound (p := (warm 9 7 93)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at93p9l7a3r0 : Cell 93 644 9 7 3 false 0 :=
  at93p9l7batch0Ok.1

theorem at93p9l7a3r1 : Cell 93 644 9 7 3 false 1 :=
  at93p9l7batch0Ok.2.1

theorem at93p9l7m3r0 : Cell 93 644 9 7 3 true 0 :=
  at93p9l7batch0Ok.2.2.1

theorem at93p9l7m3r1 : Cell 93 644 9 7 3 true 1 :=
  at93p9l7batch0Ok.2.2.2.1

theorem at93p9l7 : Sector 93 644 9 7 :=
  roots at93p9l7a3r0 at93p9l7a3r1 at93p9l7m3r0 at93p9l7m3r1

private def at93p20l8batch0 : List Branch :=
  [⟨17, true, 65479, [], 0x4b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at93p20l8batch0Ok : proved 93 644 20 8 at93p20l8batch0 := by
  apply verify_sound (p := (warm 20 8 93)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at93p20l8m18r65479 : Cell 93 644 20 8 18 true 65479 :=
  at93p20l8batch0Ok.1

private def at93p21l8batch0 : List Branch :=
  [⟨17, true, 65479, [], 0x45⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at93p21l8batch0Ok : proved 93 644 21 8 at93p21l8batch0 := by
  apply verify_sound (p := (warm 21 8 93)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at93p21l8m18r65479 : Cell 93 644 21 8 18 true 65479 :=
  at93p21l8batch0Ok.1

private def at93p11l7batch0 : List Branch :=
  [⟨17, true, 65479, [], 0x4b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at93p11l7batch0Ok : proved 93 644 11 7 at93p11l7batch0 := by
  apply verify_sound (p := (warm 11 7 93)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at93p11l7m18r65479 : Cell 93 644 11 7 18 true 65479 :=
  at93p11l7batch0Ok.1

end CollatzLocal.Narrow.TwinClaim
end
