module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAL
public import Level.Count.Angles.PrefixAO

/-! # The unmarked estimate at binary skip 205 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at205p10l7batch0 : List Branch :=
  [⟨17, false, 65422, [], 0x0c91⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p10l7batch0Ok : proved 205 823 10 7 at205p10l7batch0 := by
  apply History.verify_sound (p := prefix10p7u205) prefix10p7u205Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at205p10l7a18r65422 : Cell 205 823 10 7 18 false 65422 :=
  at205p10l7batch0Ok.1

private def at205p11l7batch0 : List Branch :=
  [⟨17, false, 65422, [], 0x0d8d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p11l7batch0Ok : proved 205 823 11 7 at205p11l7batch0 := by
  apply History.verify_sound (p := prefix11p7u205) prefix11p7u205Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at205p11l7a18r65422 : Cell 205 823 11 7 18 false 65422 :=
  at205p11l7batch0Ok.1

end CollatzLocal.Narrow.TwinClaim
end
