module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAL
public import Level.Count.Angles.PrefixAO

/-! # The unmarked estimate at binary skip 173 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at173p10l7batch0 : List Branch :=
  [⟨17, false, 65439, [], 0x0b7d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p10l7batch0Ok : proved 173 802 10 7 at173p10l7batch0 := by
  apply History.verify_sound (p := prefix10p7u173) prefix10p7u173Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at173p10l7a18r65439 : Cell 173 802 10 7 18 false 65439 :=
  at173p10l7batch0Ok.1

private def at173p11l7batch0 : List Branch :=
  [⟨17, false, 65439, [], 0x0c7a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p11l7batch0Ok : proved 173 802 11 7 at173p11l7batch0 := by
  apply History.verify_sound (p := prefix11p7u173) prefix11p7u173Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at173p11l7a18r65439 : Cell 173 802 11 7 18 false 65439 :=
  at173p11l7batch0Ok.1

end CollatzLocal.Narrow.TwinClaim
end
