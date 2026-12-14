module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAL
public import Level.Count.Angles.PrefixAO

/-! # The unmarked estimate at binary skip 165 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at165p10l7batch0 : List Branch :=
  [⟨17, true, 65444, [], 0x0c77⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p10l7batch0Ok : proved 165 802 10 7 at165p10l7batch0 := by
  apply History.verify_sound (p := prefix10p7u165) prefix10p7u165Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at165p10l7m18r65444 : Cell 165 802 10 7 18 true 65444 :=
  at165p10l7batch0Ok.1

private def at165p11l7batch0 : List Branch :=
  [⟨17, true, 65444, [], 0x0c78⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p11l7batch0Ok : proved 165 802 11 7 at165p11l7batch0 := by
  apply History.verify_sound (p := prefix11p7u165) prefix11p7u165Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at165p11l7m18r65444 : Cell 165 802 11 7 18 true 65444 :=
  at165p11l7batch0Ok.1

end CollatzLocal.Narrow.TwinClaim
end
