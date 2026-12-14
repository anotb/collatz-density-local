module

public import Level.Count.Estimate.TwinClaimGroup

/-! # The unmarked estimate at binary skip 69 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at69p8l7batch0 : List Branch :=
  [⟨2, false, 0, [], 0x3333003300333300330000⟩,
   ⟨2, false, 1, [], 0x333300340034330000⟩,
   ⟨2, true, 0, [], 0x333400333500003334003333000000⟩,
   ⟨2, true, 1, [], 0x3333330000333400003334003333000000⟩]

set_option maxHeartbeats 22000000 in
private theorem at69p8l7batch0Ok : proved 69 644 8 7 at69p8l7batch0 := by
  apply verify_sound (p := (warm 8 7 69)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at69p8l7a3r0 : Cell 69 644 8 7 3 false 0 :=
  at69p8l7batch0Ok.1

theorem at69p8l7a3r1 : Cell 69 644 8 7 3 false 1 :=
  at69p8l7batch0Ok.2.1

theorem at69p8l7m3r0 : Cell 69 644 8 7 3 true 0 :=
  at69p8l7batch0Ok.2.2.1

theorem at69p8l7m3r1 : Cell 69 644 8 7 3 true 1 :=
  at69p8l7batch0Ok.2.2.2.1

theorem at69p8l7 : Sector 69 644 8 7 :=
  roots at69p8l7a3r0 at69p8l7a3r1 at69p8l7m3r0 at69p8l7m3r1

private def at69p9l7batch0 : List Branch :=
  [⟨2, false, 0, [], 0x333300333300330000⟩,
   ⟨2, false, 1, [], 0x33330034330000⟩,
   ⟨2, true, 0, [], 0x333300333300003335003333000000⟩,
   ⟨2, true, 1, [], 0x33330033330000333300340000⟩]

set_option maxHeartbeats 22000000 in
private theorem at69p9l7batch0Ok : proved 69 644 9 7 at69p9l7batch0 := by
  apply verify_sound (p := (warm 9 7 69)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at69p9l7a3r0 : Cell 69 644 9 7 3 false 0 :=
  at69p9l7batch0Ok.1

theorem at69p9l7a3r1 : Cell 69 644 9 7 3 false 1 :=
  at69p9l7batch0Ok.2.1

theorem at69p9l7m3r0 : Cell 69 644 9 7 3 true 0 :=
  at69p9l7batch0Ok.2.2.1

theorem at69p9l7m3r1 : Cell 69 644 9 7 3 true 1 :=
  at69p9l7batch0Ok.2.2.2.1

theorem at69p9l7 : Sector 69 644 9 7 :=
  roots at69p9l7a3r0 at69p9l7a3r1 at69p9l7m3r0 at69p9l7m3r1

private def at69p5l6batch0 : List Branch :=
  [⟨2, false, 0, [], 0x333300340033330000333300340033330033000000⟩,
   ⟨2, false, 1, [], 0x3333003400343333000000333300343300003333000000⟩,
   ⟨2, true, 0, [], 0x33330033340033000034330033330000003433003433000034330034000000⟩,
   ⟨2, true, 1, [], 0x3333003334003300003433003433000000353300333400330000343300333300000000⟩]

set_option maxHeartbeats 22000000 in
private theorem at69p5l6batch0Ok : proved 69 644 5 6 at69p5l6batch0 := by
  apply verify_sound (p := (warm 5 6 69)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at69p5l6a3r0 : Cell 69 644 5 6 3 false 0 :=
  at69p5l6batch0Ok.1

theorem at69p5l6a3r1 : Cell 69 644 5 6 3 false 1 :=
  at69p5l6batch0Ok.2.1

theorem at69p5l6m3r0 : Cell 69 644 5 6 3 true 0 :=
  at69p5l6batch0Ok.2.2.1

theorem at69p5l6m3r1 : Cell 69 644 5 6 3 true 1 :=
  at69p5l6batch0Ok.2.2.2.1

theorem at69p5l6 : Sector 69 644 5 6 :=
  roots at69p5l6a3r0 at69p5l6a3r1 at69p5l6m3r0 at69p5l6m3r1

end CollatzLocal.Narrow.TwinClaim
end
