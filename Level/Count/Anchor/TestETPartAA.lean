module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAC
public import Level.Count.Angles.PrefixAG

/-! # The unmarked estimate at binary skip 149 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at149p8l7batch0 : List Branch :=
  [⟨17, true, 65452, [], 0x0c6c⟩,
   ⟨17, true, 65450, [], 0x0c6c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p8l7batch0Ok : proved 149 802 8 7 at149p8l7batch0 := by
  apply History.verify_sound (p := prefix8p7u149) prefix8p7u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at149p8l7m18r65452 : Cell 149 802 8 7 18 true 65452 :=
  at149p8l7batch0Ok.1

theorem at149p8l7m18r65450 : Cell 149 802 8 7 18 true 65450 :=
  at149p8l7batch0Ok.2.1

private def at149p9l7batch0 : List Branch :=
  [⟨17, true, 65452, [], 0x0b6e⟩,
   ⟨17, true, 65450, [], 0x0b6e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p9l7batch0Ok : proved 149 802 9 7 at149p9l7batch0 := by
  apply History.verify_sound (p := prefix9p7u149) prefix9p7u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at149p9l7m18r65452 : Cell 149 802 9 7 18 true 65452 :=
  at149p9l7batch0Ok.1

theorem at149p9l7m18r65450 : Cell 149 802 9 7 18 true 65450 :=
  at149p9l7batch0Ok.2.1

end CollatzLocal.Narrow.TwinClaim
end
