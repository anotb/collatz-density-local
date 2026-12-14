module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixV
public import Level.Count.Angles.PrefixAA

/-! # The unmarked estimate at binary skip 141 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at141p6l10batch0 : List Branch :=
  [⟨17, false, 65456, [], 0x0d6a⟩,
   ⟨17, false, 65454, [], 0x0d6b⟩,
   ⟨17, false, 65453, [], 0x0d6a⟩,
   ⟨17, false, 65455, [], 0x0e6a⟩,
   ⟨17, true, 65456, [], 0x0e6b⟩,
   ⟨17, true, 65452, [], 0x0e69⟩,
   ⟨17, true, 65454, [], 0x0d6d156a00000e6c00000f6b0000⟩,
   ⟨17, true, 65457, [], 0x0d6b⟩,
   ⟨17, true, 65453, [], 0x0e6b⟩,
   ⟨17, true, 65455, [], 0x0f6b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p6l10batch0Ok : proved 141 802 6 10 at141p6l10batch0 := by
  apply History.verify_sound (p := prefix6p10u141) prefix6p10u141Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at141p6l10a18r65456 : Cell 141 802 6 10 18 false 65456 :=
  at141p6l10batch0Ok.1

theorem at141p6l10a18r65454 : Cell 141 802 6 10 18 false 65454 :=
  at141p6l10batch0Ok.2.1

theorem at141p6l10a18r65453 : Cell 141 802 6 10 18 false 65453 :=
  at141p6l10batch0Ok.2.2.1

theorem at141p6l10a18r65455 : Cell 141 802 6 10 18 false 65455 :=
  at141p6l10batch0Ok.2.2.2.1

theorem at141p6l10m18r65456 : Cell 141 802 6 10 18 true 65456 :=
  at141p6l10batch0Ok.2.2.2.2.1

theorem at141p6l10m18r65452 : Cell 141 802 6 10 18 true 65452 :=
  at141p6l10batch0Ok.2.2.2.2.2.1

theorem at141p6l10m18r65454 : Cell 141 802 6 10 18 true 65454 :=
  at141p6l10batch0Ok.2.2.2.2.2.2.1

theorem at141p6l10m18r65457 : Cell 141 802 6 10 18 true 65457 :=
  at141p6l10batch0Ok.2.2.2.2.2.2.2.1

theorem at141p6l10m18r65453 : Cell 141 802 6 10 18 true 65453 :=
  at141p6l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at141p6l10m18r65455 : Cell 141 802 6 10 18 true 65455 :=
  at141p6l10batch0Ok.2.2.2.2.2.2.2.2.2.1

private def at141p7l10batch0 : List Branch :=
  [⟨17, false, 65456, [], 0x0c6b⟩,
   ⟨17, false, 65454, [], 0x0f69⟩,
   ⟨17, false, 65453, [], 0x0c6b⟩,
   ⟨17, false, 65455, [], 0x0d6b⟩,
   ⟨17, true, 65456, [], 0x0e6a⟩,
   ⟨17, true, 65452, [], 0x0d6b⟩,
   ⟨17, true, 65454, [], 0x0e6b⟩,
   ⟨17, true, 65457, [], 0x0d6a⟩,
   ⟨17, true, 65453, [], 0x0c6d156900000d6c00000d6c0000⟩,
   ⟨17, true, 65455, [], 0x0e6c1462000013620000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p7l10batch0Ok : proved 141 802 7 10 at141p7l10batch0 := by
  apply History.verify_sound (p := prefix7p10u141) prefix7p10u141Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at141p7l10a18r65456 : Cell 141 802 7 10 18 false 65456 :=
  at141p7l10batch0Ok.1

theorem at141p7l10a18r65454 : Cell 141 802 7 10 18 false 65454 :=
  at141p7l10batch0Ok.2.1

theorem at141p7l10a18r65453 : Cell 141 802 7 10 18 false 65453 :=
  at141p7l10batch0Ok.2.2.1

theorem at141p7l10a18r65455 : Cell 141 802 7 10 18 false 65455 :=
  at141p7l10batch0Ok.2.2.2.1

theorem at141p7l10m18r65456 : Cell 141 802 7 10 18 true 65456 :=
  at141p7l10batch0Ok.2.2.2.2.1

theorem at141p7l10m18r65452 : Cell 141 802 7 10 18 true 65452 :=
  at141p7l10batch0Ok.2.2.2.2.2.1

theorem at141p7l10m18r65454 : Cell 141 802 7 10 18 true 65454 :=
  at141p7l10batch0Ok.2.2.2.2.2.2.1

theorem at141p7l10m18r65457 : Cell 141 802 7 10 18 true 65457 :=
  at141p7l10batch0Ok.2.2.2.2.2.2.2.1

theorem at141p7l10m18r65453 : Cell 141 802 7 10 18 true 65453 :=
  at141p7l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at141p7l10m18r65455 : Cell 141 802 7 10 18 true 65455 :=
  at141p7l10batch0Ok.2.2.2.2.2.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
