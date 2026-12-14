module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixL
public import Level.Count.Angles.PrefixQ

/-! # The unmarked estimate at binary skip 141 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at141p4l10batch0 : List Branch :=
  [⟨17, false, 65456, [], 0x0e6a⟩,
   ⟨17, false, 65452, [], 0x0d6b⟩,
   ⟨17, false, 65454, [], 0x0e6b⟩,
   ⟨17, false, 65453, [], 0x0d6c1469000013630000⟩,
   ⟨17, false, 65451, [], 0x0c6b⟩,
   ⟨17, false, 65455, [], 0x0d6d16630000156300001463000013630000⟩,
   ⟨17, true, 65456, [], 0x0f6b⟩,
   ⟨17, true, 65452, [], 0x0e6a⟩,
   ⟨17, true, 65454, [], 0x0f6c13630000⟩,
   ⟨17, true, 65457, [], 0x0d6b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p4l10batch0Ok : proved 141 802 4 10 at141p4l10batch0 := by
  apply History.verify_sound (p := prefix4p10u141) prefix4p10u141Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at141p4l10a18r65456 : Cell 141 802 4 10 18 false 65456 :=
  at141p4l10batch0Ok.1

theorem at141p4l10a18r65452 : Cell 141 802 4 10 18 false 65452 :=
  at141p4l10batch0Ok.2.1

theorem at141p4l10a18r65454 : Cell 141 802 4 10 18 false 65454 :=
  at141p4l10batch0Ok.2.2.1

theorem at141p4l10a18r65453 : Cell 141 802 4 10 18 false 65453 :=
  at141p4l10batch0Ok.2.2.2.1

theorem at141p4l10a18r65451 : Cell 141 802 4 10 18 false 65451 :=
  at141p4l10batch0Ok.2.2.2.2.1

theorem at141p4l10a18r65455 : Cell 141 802 4 10 18 false 65455 :=
  at141p4l10batch0Ok.2.2.2.2.2.1

theorem at141p4l10m18r65456 : Cell 141 802 4 10 18 true 65456 :=
  at141p4l10batch0Ok.2.2.2.2.2.2.1

theorem at141p4l10m18r65452 : Cell 141 802 4 10 18 true 65452 :=
  at141p4l10batch0Ok.2.2.2.2.2.2.2.1

theorem at141p4l10m18r65454 : Cell 141 802 4 10 18 true 65454 :=
  at141p4l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at141p4l10m18r65457 : Cell 141 802 4 10 18 true 65457 :=
  at141p4l10batch0Ok.2.2.2.2.2.2.2.2.2.1

private def at141p4l10batch1 : List Branch :=
  [⟨17, true, 65453, [], 0x0c701a6b00000c6f00000c6f00000d6e00000d6d00000d6d00000e6c0000136b0000⟩,
   ⟨17, true, 65451, [], 0x0d6a⟩,
   ⟨17, true, 65455, [], 0x0f6c1463000013630000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p4l10batch1Ok : proved 141 802 4 10 at141p4l10batch1 := by
  apply History.verify_sound (p := prefix4p10u141) prefix4p10u141Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at141p4l10m18r65453 : Cell 141 802 4 10 18 true 65453 :=
  at141p4l10batch1Ok.1

theorem at141p4l10m18r65451 : Cell 141 802 4 10 18 true 65451 :=
  at141p4l10batch1Ok.2.1

theorem at141p4l10m18r65455 : Cell 141 802 4 10 18 true 65455 :=
  at141p4l10batch1Ok.2.2.1

private def at141p5l10batch0 : List Branch :=
  [⟨17, false, 65456, [], 0x0d6b⟩,
   ⟨17, false, 65452, [], 0x0e69⟩,
   ⟨17, false, 65454, [], 0x0d6c1463000013630000⟩,
   ⟨17, false, 65453, [], 0x0d6b⟩,
   ⟨17, false, 65451, [], 0x0c6c1467000013630000⟩,
   ⟨17, false, 65455, [], 0x0e6b⟩,
   ⟨17, true, 65456, [], 0x0e6c1463000013630000⟩,
   ⟨17, true, 65452, [], 0x0d6b⟩,
   ⟨17, true, 65454, [], 0x0e6c1463000013630000⟩,
   ⟨17, true, 65457, [], 0x0e6a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p5l10batch0Ok : proved 141 802 5 10 at141p5l10batch0 := by
  apply History.verify_sound (p := prefix5p10u141) prefix5p10u141Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at141p5l10a18r65456 : Cell 141 802 5 10 18 false 65456 :=
  at141p5l10batch0Ok.1

theorem at141p5l10a18r65452 : Cell 141 802 5 10 18 false 65452 :=
  at141p5l10batch0Ok.2.1

theorem at141p5l10a18r65454 : Cell 141 802 5 10 18 false 65454 :=
  at141p5l10batch0Ok.2.2.1

theorem at141p5l10a18r65453 : Cell 141 802 5 10 18 false 65453 :=
  at141p5l10batch0Ok.2.2.2.1

theorem at141p5l10a18r65451 : Cell 141 802 5 10 18 false 65451 :=
  at141p5l10batch0Ok.2.2.2.2.1

theorem at141p5l10a18r65455 : Cell 141 802 5 10 18 false 65455 :=
  at141p5l10batch0Ok.2.2.2.2.2.1

theorem at141p5l10m18r65456 : Cell 141 802 5 10 18 true 65456 :=
  at141p5l10batch0Ok.2.2.2.2.2.2.1

theorem at141p5l10m18r65452 : Cell 141 802 5 10 18 true 65452 :=
  at141p5l10batch0Ok.2.2.2.2.2.2.2.1

theorem at141p5l10m18r65454 : Cell 141 802 5 10 18 true 65454 :=
  at141p5l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at141p5l10m18r65457 : Cell 141 802 5 10 18 true 65457 :=
  at141p5l10batch0Ok.2.2.2.2.2.2.2.2.2.1

private def at141p5l10batch1 : List Branch :=
  [⟨17, true, 65453, [], 0x0e6c13630000⟩,
   ⟨17, true, 65451, [], 0x0c6b⟩,
   ⟨17, true, 65455, [], 0x0e6d16630000156300001463000013630000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p5l10batch1Ok : proved 141 802 5 10 at141p5l10batch1 := by
  apply History.verify_sound (p := prefix5p10u141) prefix5p10u141Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at141p5l10m18r65453 : Cell 141 802 5 10 18 true 65453 :=
  at141p5l10batch1Ok.1

theorem at141p5l10m18r65451 : Cell 141 802 5 10 18 true 65451 :=
  at141p5l10batch1Ok.2.1

theorem at141p5l10m18r65455 : Cell 141 802 5 10 18 true 65455 :=
  at141p5l10batch1Ok.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
