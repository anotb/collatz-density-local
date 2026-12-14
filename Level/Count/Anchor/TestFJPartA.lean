module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixCR
public import Level.Count.Angles.PrefixA

/-! # The unmarked estimate at binary skip 165 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at165p0l11batch0 : List Branch :=
  [⟨11, true, 481, [], 0x0d770d780000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p0l11batch0Ok : proved 165 802 0 11 at165p0l11batch0 := by
  apply History.verify_sound (p := prefix0p11u165) prefix0p11u165Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at165p0l11m12r481 : Cell 165 802 0 11 12 true 481 :=
  at165p0l11batch0Ok.1

private def at165p1l11batch0 : List Branch :=
  [⟨11, true, 481, [], 0x0d730d770000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p1l11batch0Ok : proved 165 802 1 11 at165p1l11batch0 := by
  apply History.verify_sound (p := prefix1p11u165) prefix1p11u165Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at165p1l11m12r481 : Cell 165 802 1 11 12 true 481 :=
  at165p1l11batch0Ok.1

end CollatzLocal.Narrow.TwinClaim
end
