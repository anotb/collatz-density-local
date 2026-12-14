module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAC
public import Level.Count.Angles.PrefixAG

/-! # The unmarked estimate at binary skip 165 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at165p8l7batch0 : List Branch :=
  [⟨17, false, 65444, [], 0x0c77⟩,
   ⟨17, false, 65442, [], 0x0c78⟩,
   ⟨17, false, 65445, [], 0x0d75⟩,
   ⟨17, false, 65443, [], 0x0d77⟩,
   ⟨17, true, 65440, [], 0x0c78⟩,
   ⟨17, true, 65444, [], 0x0e78⟩,
   ⟨17, true, 65442, [], 0x0d78⟩,
   ⟨17, true, 65441, [], 0x0d77⟩,
   ⟨17, true, 65445, [], 0x0d78⟩,
   ⟨17, true, 65443, [], 0x0e78⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p8l7batch0Ok : proved 165 802 8 7 at165p8l7batch0 := by
  apply History.verify_sound (p := prefix8p7u165) prefix8p7u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at165p8l7a18r65444 : Cell 165 802 8 7 18 false 65444 :=
  at165p8l7batch0Ok.1

theorem at165p8l7a18r65442 : Cell 165 802 8 7 18 false 65442 :=
  at165p8l7batch0Ok.2.1

theorem at165p8l7a18r65445 : Cell 165 802 8 7 18 false 65445 :=
  at165p8l7batch0Ok.2.2.1

theorem at165p8l7a18r65443 : Cell 165 802 8 7 18 false 65443 :=
  at165p8l7batch0Ok.2.2.2.1

theorem at165p8l7m18r65440 : Cell 165 802 8 7 18 true 65440 :=
  at165p8l7batch0Ok.2.2.2.2.1

theorem at165p8l7m18r65444 : Cell 165 802 8 7 18 true 65444 :=
  at165p8l7batch0Ok.2.2.2.2.2.1

theorem at165p8l7m18r65442 : Cell 165 802 8 7 18 true 65442 :=
  at165p8l7batch0Ok.2.2.2.2.2.2.1

theorem at165p8l7m18r65441 : Cell 165 802 8 7 18 true 65441 :=
  at165p8l7batch0Ok.2.2.2.2.2.2.2.1

theorem at165p8l7m18r65445 : Cell 165 802 8 7 18 true 65445 :=
  at165p8l7batch0Ok.2.2.2.2.2.2.2.2.1

theorem at165p8l7m18r65443 : Cell 165 802 8 7 18 true 65443 :=
  at165p8l7batch0Ok.2.2.2.2.2.2.2.2.2.1

private def at165p9l7batch0 : List Branch :=
  [⟨17, false, 65444, [], 0x0c78⟩,
   ⟨17, false, 65442, [], 0x0c77⟩,
   ⟨17, false, 65445, [], 0x0b78⟩,
   ⟨17, false, 65443, [], 0x0c78⟩,
   ⟨17, true, 65440, [], 0x0c76⟩,
   ⟨17, true, 65444, [], 0x0d78⟩,
   ⟨17, true, 65442, [], 0x0e76⟩,
   ⟨17, true, 65441, [], 0x0c78⟩,
   ⟨17, true, 65445, [], 0x0d77⟩,
   ⟨17, true, 65443, [], 0x0d77⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p9l7batch0Ok : proved 165 802 9 7 at165p9l7batch0 := by
  apply History.verify_sound (p := prefix9p7u165) prefix9p7u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at165p9l7a18r65444 : Cell 165 802 9 7 18 false 65444 :=
  at165p9l7batch0Ok.1

theorem at165p9l7a18r65442 : Cell 165 802 9 7 18 false 65442 :=
  at165p9l7batch0Ok.2.1

theorem at165p9l7a18r65445 : Cell 165 802 9 7 18 false 65445 :=
  at165p9l7batch0Ok.2.2.1

theorem at165p9l7a18r65443 : Cell 165 802 9 7 18 false 65443 :=
  at165p9l7batch0Ok.2.2.2.1

theorem at165p9l7m18r65440 : Cell 165 802 9 7 18 true 65440 :=
  at165p9l7batch0Ok.2.2.2.2.1

theorem at165p9l7m18r65444 : Cell 165 802 9 7 18 true 65444 :=
  at165p9l7batch0Ok.2.2.2.2.2.1

theorem at165p9l7m18r65442 : Cell 165 802 9 7 18 true 65442 :=
  at165p9l7batch0Ok.2.2.2.2.2.2.1

theorem at165p9l7m18r65441 : Cell 165 802 9 7 18 true 65441 :=
  at165p9l7batch0Ok.2.2.2.2.2.2.2.1

theorem at165p9l7m18r65445 : Cell 165 802 9 7 18 true 65445 :=
  at165p9l7batch0Ok.2.2.2.2.2.2.2.2.1

theorem at165p9l7m18r65443 : Cell 165 802 9 7 18 true 65443 :=
  at165p9l7batch0Ok.2.2.2.2.2.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
