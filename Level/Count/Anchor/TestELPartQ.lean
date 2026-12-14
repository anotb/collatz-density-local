module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixT
public import Level.Count.Angles.PrefixY

/-! # The unmarked estimate at binary skip 141 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at141p6l8batch0 : List Branch :=
  [⟨17, false, 65456, [], 0x0c69⟩,
   ⟨17, false, 65454, [], 0x0c69⟩,
   ⟨17, false, 65457, [], 0x0c68⟩,
   ⟨17, false, 65455, [], 0x0c6a⟩,
   ⟨17, true, 65456, [], 0x0e69⟩,
   ⟨17, true, 65458, [], 0x0c6a⟩,
   ⟨17, true, 65454, [], 0x0d6a⟩,
   ⟨17, true, 65457, [], 0x0e68⟩,
   ⟨17, true, 65453, [], 0x0d69⟩,
   ⟨17, true, 65455, [], 0x0e69⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p6l8batch0Ok : proved 141 802 6 8 at141p6l8batch0 := by
  apply History.verify_sound (p := prefix6p8u141) prefix6p8u141Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at141p6l8a18r65456 : Cell 141 802 6 8 18 false 65456 :=
  at141p6l8batch0Ok.1

theorem at141p6l8a18r65454 : Cell 141 802 6 8 18 false 65454 :=
  at141p6l8batch0Ok.2.1

theorem at141p6l8a18r65457 : Cell 141 802 6 8 18 false 65457 :=
  at141p6l8batch0Ok.2.2.1

theorem at141p6l8a18r65455 : Cell 141 802 6 8 18 false 65455 :=
  at141p6l8batch0Ok.2.2.2.1

theorem at141p6l8m18r65456 : Cell 141 802 6 8 18 true 65456 :=
  at141p6l8batch0Ok.2.2.2.2.1

theorem at141p6l8m18r65458 : Cell 141 802 6 8 18 true 65458 :=
  at141p6l8batch0Ok.2.2.2.2.2.1

theorem at141p6l8m18r65454 : Cell 141 802 6 8 18 true 65454 :=
  at141p6l8batch0Ok.2.2.2.2.2.2.1

theorem at141p6l8m18r65457 : Cell 141 802 6 8 18 true 65457 :=
  at141p6l8batch0Ok.2.2.2.2.2.2.2.1

theorem at141p6l8m18r65453 : Cell 141 802 6 8 18 true 65453 :=
  at141p6l8batch0Ok.2.2.2.2.2.2.2.2.1

theorem at141p6l8m18r65455 : Cell 141 802 6 8 18 true 65455 :=
  at141p6l8batch0Ok.2.2.2.2.2.2.2.2.2.1

private def at141p7l8batch0 : List Branch :=
  [⟨17, false, 65456, [], 0x0c6a⟩,
   ⟨17, false, 65454, [], 0x0c68⟩,
   ⟨17, false, 65457, [], 0x0b6a⟩,
   ⟨17, false, 65455, [], 0x0c69⟩,
   ⟨17, true, 65456, [], 0x0d6a⟩,
   ⟨17, true, 65458, [], 0x0e66⟩,
   ⟨17, true, 65454, [], 0x0d69⟩,
   ⟨17, true, 65457, [], 0x0c6a⟩,
   ⟨17, true, 65453, [], 0x0c69⟩,
   ⟨17, true, 65455, [], 0x0e68⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p7l8batch0Ok : proved 141 802 7 8 at141p7l8batch0 := by
  apply History.verify_sound (p := prefix7p8u141) prefix7p8u141Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at141p7l8a18r65456 : Cell 141 802 7 8 18 false 65456 :=
  at141p7l8batch0Ok.1

theorem at141p7l8a18r65454 : Cell 141 802 7 8 18 false 65454 :=
  at141p7l8batch0Ok.2.1

theorem at141p7l8a18r65457 : Cell 141 802 7 8 18 false 65457 :=
  at141p7l8batch0Ok.2.2.1

theorem at141p7l8a18r65455 : Cell 141 802 7 8 18 false 65455 :=
  at141p7l8batch0Ok.2.2.2.1

theorem at141p7l8m18r65456 : Cell 141 802 7 8 18 true 65456 :=
  at141p7l8batch0Ok.2.2.2.2.1

theorem at141p7l8m18r65458 : Cell 141 802 7 8 18 true 65458 :=
  at141p7l8batch0Ok.2.2.2.2.2.1

theorem at141p7l8m18r65454 : Cell 141 802 7 8 18 true 65454 :=
  at141p7l8batch0Ok.2.2.2.2.2.2.1

theorem at141p7l8m18r65457 : Cell 141 802 7 8 18 true 65457 :=
  at141p7l8batch0Ok.2.2.2.2.2.2.2.1

theorem at141p7l8m18r65453 : Cell 141 802 7 8 18 true 65453 :=
  at141p7l8batch0Ok.2.2.2.2.2.2.2.2.1

theorem at141p7l8m18r65455 : Cell 141 802 7 8 18 true 65455 :=
  at141p7l8batch0Ok.2.2.2.2.2.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
