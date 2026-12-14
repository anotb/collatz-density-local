module

public import Level.Count.Estimate.TwinClaimHistory

/-! # The unmarked estimate at binary skip 205 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at205p16l8batch0 : List Branch :=
  [⟨17, true, 65422, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p16l8batch0Ok : proved 205 823 16 8 at205p16l8batch0 := by
  apply History.verify_sound (p := (warm 16 8 205)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at205p16l8m18r65422 : Cell 205 823 16 8 18 true 65422 :=
  at205p16l8batch0Ok.1

private def at205p17l8batch0 : List Branch :=
  [⟨17, true, 65422, [], 0x0e8f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p17l8batch0Ok : proved 205 823 17 8 at205p17l8batch0 := by
  apply History.verify_sound (p := (warm 17 8 205)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at205p17l8m18r65422 : Cell 205 823 17 8 18 true 65422 :=
  at205p17l8batch0Ok.1

end CollatzLocal.Narrow.TwinClaim
end
