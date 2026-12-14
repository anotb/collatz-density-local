module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixA
public import Level.Count.Angles.PrefixC

/-! # The unmarked estimate at binary skip 133 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at133p0l12batch0 : List Branch :=
  [⟨12, true, 53, [], 0x0d60⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at133p0l12batch0Ok : proved 133 802 0 12 at133p0l12batch0 := by
  apply History.verify_sound (p := prefix0p12u133) prefix0p12u133Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at133p0l12m13r53 : Cell 133 802 0 12 13 true 53 :=
  at133p0l12batch0Ok.1

private def at133p1l12batch0 : List Branch :=
  [⟨12, true, 53, [], 0x0d60⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at133p1l12batch0Ok : proved 133 802 1 12 at133p1l12batch0 := by
  apply History.verify_sound (p := prefix1p12u133) prefix1p12u133Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at133p1l12m13r53 : Cell 133 802 1 12 13 true 53 :=
  at133p1l12batch0Ok.1

end CollatzLocal.Narrow.TwinClaim
end
