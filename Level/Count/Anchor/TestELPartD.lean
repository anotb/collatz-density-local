module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixE
public import Level.Count.Angles.PrefixH

/-! # The unmarked estimate at binary skip 141 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at141p2l10batch0 : List Branch :=
  [⟨17, false, 65456, [], 0x0e6c1463000013630000⟩,
   ⟨17, false, 65452, [], 0x0e6b⟩,
   ⟨17, false, 65454, [], 0x0e6d156c0000146b0000136b0000⟩,
   ⟨17, false, 65457, [], 0x0e69⟩,
   ⟨17, false, 65453, [], 0x0f6c136a0000⟩,
   ⟨17, false, 65451, [], 0x0d6b⟩,
   ⟨17, false, 65455, [], 0x0e6d156300001463000013630000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p2l10batch0Ok : proved 141 802 2 10 at141p2l10batch0 := by
  apply History.verify_sound (p := prefix2p10u141) prefix2p10u141Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at141p2l10a18r65456 : Cell 141 802 2 10 18 false 65456 :=
  at141p2l10batch0Ok.1

theorem at141p2l10a18r65452 : Cell 141 802 2 10 18 false 65452 :=
  at141p2l10batch0Ok.2.1

theorem at141p2l10a18r65454 : Cell 141 802 2 10 18 false 65454 :=
  at141p2l10batch0Ok.2.2.1

theorem at141p2l10a18r65457 : Cell 141 802 2 10 18 false 65457 :=
  at141p2l10batch0Ok.2.2.2.1

theorem at141p2l10a18r65453 : Cell 141 802 2 10 18 false 65453 :=
  at141p2l10batch0Ok.2.2.2.2.1

theorem at141p2l10a18r65451 : Cell 141 802 2 10 18 false 65451 :=
  at141p2l10batch0Ok.2.2.2.2.2.1

theorem at141p2l10a18r65455 : Cell 141 802 2 10 18 false 65455 :=
  at141p2l10batch0Ok.2.2.2.2.2.2.1

private def at141p2l10batch1 : List Branch :=
  [⟨17, true, 65456, [], 0x116c1463000013630000⟩,
   ⟨17, true, 65448, [], 0x0c6b⟩,
   ⟨17, true, 65452, [], 0x0e6d156a00000e6c00000e6c0000⟩,
   ⟨13, true, 2098, [], 0x0d63⟩,
   ⟨17, true, 65450, [], 0x0e6a⟩,
   ⟨17, true, 65454, [], 0x0e6f186d00000e6e00000e6e0000156c0000146a0000136c0000⟩,
   ⟨17, true, 65457, [], 0x0e6b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p2l10batch1Ok : proved 141 802 2 10 at141p2l10batch1 := by
  apply History.verify_sound (p := prefix2p10u141) prefix2p10u141Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at141p2l10m18r65456 : Cell 141 802 2 10 18 true 65456 :=
  at141p2l10batch1Ok.1

theorem at141p2l10m18r65448 : Cell 141 802 2 10 18 true 65448 :=
  at141p2l10batch1Ok.2.1

theorem at141p2l10m18r65452 : Cell 141 802 2 10 18 true 65452 :=
  at141p2l10batch1Ok.2.2.1

theorem at141p2l10m14r2098 : Cell 141 802 2 10 14 true 2098 :=
  at141p2l10batch1Ok.2.2.2.1

theorem at141p2l10m18r65450 : Cell 141 802 2 10 18 true 65450 :=
  at141p2l10batch1Ok.2.2.2.2.1

theorem at141p2l10m18r65454 : Cell 141 802 2 10 18 true 65454 :=
  at141p2l10batch1Ok.2.2.2.2.2.1

theorem at141p2l10m18r65457 : Cell 141 802 2 10 18 true 65457 :=
  at141p2l10batch1Ok.2.2.2.2.2.2.1

private def at141p2l10batch2 : List Branch :=
  [⟨17, true, 65453, [], 0x0f6d166c0000156b0000146c0000136b0000⟩,
   ⟨17, true, 65451, [], 0x0f6a⟩,
   ⟨17, true, 65455, [], 0x0d6f186d00000e6e0000166c0000156d00001463000013630000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p2l10batch2Ok : proved 141 802 2 10 at141p2l10batch2 := by
  apply History.verify_sound (p := prefix2p10u141) prefix2p10u141Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at141p2l10m18r65453 : Cell 141 802 2 10 18 true 65453 :=
  at141p2l10batch2Ok.1

theorem at141p2l10m18r65451 : Cell 141 802 2 10 18 true 65451 :=
  at141p2l10batch2Ok.2.1

theorem at141p2l10m18r65455 : Cell 141 802 2 10 18 true 65455 :=
  at141p2l10batch2Ok.2.2.1

private def at141p3l10batch0 : List Branch :=
  [⟨17, false, 65456, [], 0x0e6b⟩,
   ⟨17, false, 65452, [], 0x0e6a⟩,
   ⟨17, false, 65454, [], 0x0e6c13630000⟩,
   ⟨17, false, 65457, [], 0x0d6b⟩,
   ⟨17, false, 65453, [], 0x0e6b⟩,
   ⟨17, false, 65451, [], 0x0d6a⟩,
   ⟨17, false, 65455, [], 0x0e6c1463000013630000⟩,
   ⟨17, true, 65456, [], 0x0e6c156300001463000013630000⟩,
   ⟨17, true, 65448, [], 0x0d68⟩,
   ⟨17, true, 65452, [], 0x0e6b⟩,
   ⟨13, true, 2098, [], 0x0d63⟩,
   ⟨17, true, 65450, [], 0x0c6b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p3l10batch0Ok : proved 141 802 3 10 at141p3l10batch0 := by
  apply History.verify_sound (p := prefix3p10u141) prefix3p10u141Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at141p3l10a18r65456 : Cell 141 802 3 10 18 false 65456 :=
  at141p3l10batch0Ok.1

theorem at141p3l10a18r65452 : Cell 141 802 3 10 18 false 65452 :=
  at141p3l10batch0Ok.2.1

theorem at141p3l10a18r65454 : Cell 141 802 3 10 18 false 65454 :=
  at141p3l10batch0Ok.2.2.1

theorem at141p3l10a18r65457 : Cell 141 802 3 10 18 false 65457 :=
  at141p3l10batch0Ok.2.2.2.1

theorem at141p3l10a18r65453 : Cell 141 802 3 10 18 false 65453 :=
  at141p3l10batch0Ok.2.2.2.2.1

theorem at141p3l10a18r65451 : Cell 141 802 3 10 18 false 65451 :=
  at141p3l10batch0Ok.2.2.2.2.2.1

theorem at141p3l10a18r65455 : Cell 141 802 3 10 18 false 65455 :=
  at141p3l10batch0Ok.2.2.2.2.2.2.1

theorem at141p3l10m18r65456 : Cell 141 802 3 10 18 true 65456 :=
  at141p3l10batch0Ok.2.2.2.2.2.2.2.1

theorem at141p3l10m18r65448 : Cell 141 802 3 10 18 true 65448 :=
  at141p3l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at141p3l10m18r65452 : Cell 141 802 3 10 18 true 65452 :=
  at141p3l10batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at141p3l10m14r2098 : Cell 141 802 3 10 14 true 2098 :=
  at141p3l10batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at141p3l10m18r65450 : Cell 141 802 3 10 18 true 65450 :=
  at141p3l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

private def at141p3l10batch1 : List Branch :=
  [⟨17, true, 65454, [], 0x0e6e176b00000e6d00000e6d0000146c000013630000⟩,
   ⟨17, true, 65457, [], 0x1169⟩,
   ⟨17, true, 65453, [], 0x0f6c146a00000f6c0000⟩,
   ⟨17, true, 65451, [], 0x0d6b⟩,
   ⟨17, true, 65455, [], 0x0e6e176c000016630000156300001463000013630000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p3l10batch1Ok : proved 141 802 3 10 at141p3l10batch1 := by
  apply History.verify_sound (p := prefix3p10u141) prefix3p10u141Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at141p3l10m18r65454 : Cell 141 802 3 10 18 true 65454 :=
  at141p3l10batch1Ok.1

theorem at141p3l10m18r65457 : Cell 141 802 3 10 18 true 65457 :=
  at141p3l10batch1Ok.2.1

theorem at141p3l10m18r65453 : Cell 141 802 3 10 18 true 65453 :=
  at141p3l10batch1Ok.2.2.1

theorem at141p3l10m18r65451 : Cell 141 802 3 10 18 true 65451 :=
  at141p3l10batch1Ok.2.2.2.1

theorem at141p3l10m18r65455 : Cell 141 802 3 10 18 true 65455 :=
  at141p3l10batch1Ok.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
