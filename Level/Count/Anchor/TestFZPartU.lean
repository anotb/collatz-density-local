module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAC
public import Level.Count.Angles.PrefixAG

/-! # The unmarked estimate at binary skip 181 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at181p8l7batch0 : List Branch :=
  [⟨17, false, 65437, [], 0x0a82⟩,
   ⟨17, false, 65435, [], 0x0b82⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p8l7batch0Ok : proved 181 823 8 7 at181p8l7batch0 := by
  apply History.verify_sound (p := prefix8p7u181) prefix8p7u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at181p8l7a18r65437 : Cell 181 823 8 7 18 false 65437 :=
  at181p8l7batch0Ok.1

theorem at181p8l7a18r65435 : Cell 181 823 8 7 18 false 65435 :=
  at181p8l7batch0Ok.2.1

private def at181p9l7batch0 : List Branch :=
  [⟨17, false, 65437, [], 0x0c7e⟩,
   ⟨17, false, 65435, [], 0x0c7f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p9l7batch0Ok : proved 181 823 9 7 at181p9l7batch0 := by
  apply History.verify_sound (p := prefix9p7u181) prefix9p7u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at181p9l7a18r65437 : Cell 181 823 9 7 18 false 65437 :=
  at181p9l7batch0Ok.1

theorem at181p9l7a18r65435 : Cell 181 823 9 7 18 false 65435 :=
  at181p9l7batch0Ok.2.1

end CollatzLocal.Narrow.TwinClaim
end
