module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAC
public import Level.Count.Angles.PrefixAG

/-! # The unmarked estimate at binary skip 189 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at189p8l7batch0 : List Branch :=
  [⟨17, true, 65430, [], 0x0d85⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p8l7batch0Ok : proved 189 823 8 7 at189p8l7batch0 := by
  apply History.verify_sound (p := prefix8p7u189) prefix8p7u189Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at189p8l7m18r65430 : Cell 189 823 8 7 18 true 65430 :=
  at189p8l7batch0Ok.1

private def at189p9l7batch0 : List Branch :=
  [⟨17, true, 65430, [], 0x0c87⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p9l7batch0Ok : proved 189 823 9 7 at189p9l7batch0 := by
  apply History.verify_sound (p := prefix9p7u189) prefix9p7u189Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at189p9l7m18r65430 : Cell 189 823 9 7 18 true 65430 :=
  at189p9l7batch0Ok.1

end CollatzLocal.Narrow.TwinClaim
end
