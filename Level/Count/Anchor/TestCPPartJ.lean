module

public import Level.Count.Estimate.TwinClaimGroup

/-! # The unmarked estimate at binary skip 93 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at93p10l10batch0 : List Branch :=
  [⟨17, false, 65478, [], 0x49⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at93p10l10batch0Ok : proved 93 644 10 10 at93p10l10batch0 := by
  apply verify_sound (p := (warm 10 10 93)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at93p10l10a18r65478 : Cell 93 644 10 10 18 false 65478 :=
  at93p10l10batch0Ok.1

private def at93p11l10batch0 : List Branch :=
  [⟨17, false, 65478, [], 0x4c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at93p11l10batch0Ok : proved 93 644 11 10 at93p11l10batch0 := by
  apply verify_sound (p := (warm 11 10 93)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at93p11l10a18r65478 : Cell 93 644 11 10 18 false 65478 :=
  at93p11l10batch0Ok.1

end CollatzLocal.Narrow.TwinClaim
end
