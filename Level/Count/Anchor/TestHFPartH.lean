module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixS
public import Level.Count.Angles.PrefixX

/-! # The unmarked estimate at binary skip 213 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at213p6l7batch0 : List Branch :=
  [⟨17, true, 65411, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at213p6l7batch0Ok : proved 213 823 6 7 at213p6l7batch0 := by
  apply History.verify_sound (p := prefix6p7u213) prefix6p7u213Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at213p6l7m18r65411 : Cell 213 823 6 7 18 true 65411 :=
  at213p6l7batch0Ok.1

private def at213p7l7batch0 : List Branch :=
  [⟨17, true, 65411, [], 0x0e91⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at213p7l7batch0Ok : proved 213 823 7 7 at213p7l7batch0 := by
  apply History.verify_sound (p := prefix7p7u213) prefix7p7u213Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at213p7l7m18r65411 : Cell 213 823 7 7 18 true 65411 :=
  at213p7l7batch0Ok.1

end CollatzLocal.Narrow.TwinClaim
end
