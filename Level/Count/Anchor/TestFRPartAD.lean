module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAC
public import Level.Count.Angles.PrefixAG

/-! # The unmarked estimate at binary skip 173 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at173p8l7batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0c7d⟩,
   ⟨17, false, 65442, [], 0x0b7d⟩,
   ⟨17, false, 65438, [], 0x0c7d⟩,
   ⟨17, false, 65439, [], 0x0d7c⟩,
   ⟨17, true, 65440, [], 0x0d7d⟩,
   ⟨17, true, 65436, [], 0x0d7c⟩,
   ⟨17, true, 65438, [], 0x0d7d⟩,
   ⟨17, true, 65437, [], 0x0d7d⟩,
   ⟨17, true, 65439, [], 0x0d7d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p8l7batch0Ok : proved 173 802 8 7 at173p8l7batch0 := by
  apply History.verify_sound (p := prefix8p7u173) prefix8p7u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at173p8l7a18r65440 : Cell 173 802 8 7 18 false 65440 :=
  at173p8l7batch0Ok.1

theorem at173p8l7a18r65442 : Cell 173 802 8 7 18 false 65442 :=
  at173p8l7batch0Ok.2.1

theorem at173p8l7a18r65438 : Cell 173 802 8 7 18 false 65438 :=
  at173p8l7batch0Ok.2.2.1

theorem at173p8l7a18r65439 : Cell 173 802 8 7 18 false 65439 :=
  at173p8l7batch0Ok.2.2.2.1

theorem at173p8l7m18r65440 : Cell 173 802 8 7 18 true 65440 :=
  at173p8l7batch0Ok.2.2.2.2.1

theorem at173p8l7m18r65436 : Cell 173 802 8 7 18 true 65436 :=
  at173p8l7batch0Ok.2.2.2.2.2.1

theorem at173p8l7m18r65438 : Cell 173 802 8 7 18 true 65438 :=
  at173p8l7batch0Ok.2.2.2.2.2.2.1

theorem at173p8l7m18r65437 : Cell 173 802 8 7 18 true 65437 :=
  at173p8l7batch0Ok.2.2.2.2.2.2.2.1

theorem at173p8l7m18r65439 : Cell 173 802 8 7 18 true 65439 :=
  at173p8l7batch0Ok.2.2.2.2.2.2.2.2.1

private def at173p9l7batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0e7a⟩,
   ⟨17, false, 65442, [], 0x0d79⟩,
   ⟨17, false, 65438, [], 0x0c7c⟩,
   ⟨17, false, 65439, [], 0x0b7d⟩,
   ⟨17, true, 65440, [], 0x0c7d⟩,
   ⟨17, true, 65436, [], 0x0c7d⟩,
   ⟨17, true, 65438, [], 0x0c7d⟩,
   ⟨17, true, 65437, [], 0x0e7b⟩,
   ⟨17, true, 65439, [], 0x0c7d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p9l7batch0Ok : proved 173 802 9 7 at173p9l7batch0 := by
  apply History.verify_sound (p := prefix9p7u173) prefix9p7u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at173p9l7a18r65440 : Cell 173 802 9 7 18 false 65440 :=
  at173p9l7batch0Ok.1

theorem at173p9l7a18r65442 : Cell 173 802 9 7 18 false 65442 :=
  at173p9l7batch0Ok.2.1

theorem at173p9l7a18r65438 : Cell 173 802 9 7 18 false 65438 :=
  at173p9l7batch0Ok.2.2.1

theorem at173p9l7a18r65439 : Cell 173 802 9 7 18 false 65439 :=
  at173p9l7batch0Ok.2.2.2.1

theorem at173p9l7m18r65440 : Cell 173 802 9 7 18 true 65440 :=
  at173p9l7batch0Ok.2.2.2.2.1

theorem at173p9l7m18r65436 : Cell 173 802 9 7 18 true 65436 :=
  at173p9l7batch0Ok.2.2.2.2.2.1

theorem at173p9l7m18r65438 : Cell 173 802 9 7 18 true 65438 :=
  at173p9l7batch0Ok.2.2.2.2.2.2.1

theorem at173p9l7m18r65437 : Cell 173 802 9 7 18 true 65437 :=
  at173p9l7batch0Ok.2.2.2.2.2.2.2.1

theorem at173p9l7m18r65439 : Cell 173 802 9 7 18 true 65439 :=
  at173p9l7batch0Ok.2.2.2.2.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
