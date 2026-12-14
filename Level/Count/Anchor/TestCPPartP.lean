module

public import Level.Count.Estimate.TwinClaimGroup

/-! # The unmarked estimate at binary skip 93 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at93p7l8batch0 : List Branch :=
  [⟨2, false, 0, [], 0x4345004500444345000000434543000045464300000000454343000044454300460000004345430000454343004300000000004545004343004545000000434443000045454300000000434643000045464300430000004343430000444543000000000000⟩,
   ⟨2, false, 1, [], 0x434500440045434400000043460045464300430000000044450043430046450000004345430000454643000000000045450045434400000043464300430000454843004300430043004600000000434343000045464300430000004344430000454443000000000000⟩,
   ⟨2, true, 0, [], 0x434300450045004544460000004545430000444643004300430046000000004343004300454500004547430043004500000045464400004343004645000000000044430045004547430043004600000044464300004646450000000045444300004549430043004300430045004600000044464500004546434300000000000000⟩,
   ⟨2, true, 1, [], 0x434300460045004445460000004445430000454743004300430046000000004543440000454643004346000000004546430000434300454300460000000000434300450045004445460000004445430000434300464300450000000044464500004343004743004300460000004645450000454645000000000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at93p7l8batch0Ok : proved 93 644 7 8 at93p7l8batch0 := by
  apply verify_sound (p := (warm 7 8 93)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at93p7l8a3r0 : Cell 93 644 7 8 3 false 0 :=
  at93p7l8batch0Ok.1

theorem at93p7l8a3r1 : Cell 93 644 7 8 3 false 1 :=
  at93p7l8batch0Ok.2.1

theorem at93p7l8m3r0 : Cell 93 644 7 8 3 true 0 :=
  at93p7l8batch0Ok.2.2.1

theorem at93p7l8m3r1 : Cell 93 644 7 8 3 true 1 :=
  at93p7l8batch0Ok.2.2.2.1

theorem at93p7l8 : Sector 93 644 7 8 :=
  roots at93p7l8a3r0 at93p7l8a3r1 at93p7l8m3r0 at93p7l8m3r1

private def at93p8l8batch0 : List Branch :=
  [⟨17, true, 65480, [], 0x4b⟩,
   ⟨17, true, 65481, [], 0x49⟩,
   ⟨17, true, 65479, [], 0x4a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at93p8l8batch0Ok : proved 93 644 8 8 at93p8l8batch0 := by
  apply verify_sound (p := (warm 8 8 93)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at93p8l8m18r65480 : Cell 93 644 8 8 18 true 65480 :=
  at93p8l8batch0Ok.1

theorem at93p8l8m18r65481 : Cell 93 644 8 8 18 true 65481 :=
  at93p8l8batch0Ok.2.1

theorem at93p8l8m18r65479 : Cell 93 644 8 8 18 true 65479 :=
  at93p8l8batch0Ok.2.2.1

private def at93p9l8batch0 : List Branch :=
  [⟨17, true, 65480, [], 0x4a⟩,
   ⟨17, true, 65481, [], 0x4b⟩,
   ⟨17, true, 65479, [], 0x4b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at93p9l8batch0Ok : proved 93 644 9 8 at93p9l8batch0 := by
  apply verify_sound (p := (warm 9 8 93)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at93p9l8m18r65480 : Cell 93 644 9 8 18 true 65480 :=
  at93p9l8batch0Ok.1

theorem at93p9l8m18r65481 : Cell 93 644 9 8 18 true 65481 :=
  at93p9l8batch0Ok.2.1

theorem at93p9l8m18r65479 : Cell 93 644 9 8 18 true 65479 :=
  at93p9l8batch0Ok.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
