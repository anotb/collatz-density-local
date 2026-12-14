module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixH

/-! # The unmarked estimate at binary skip 165 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at165p3l10batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0f7d177b00000f7d0000157c0000147b000013720000⟩,
   ⟨17, false, 65444, [], 0x0f7c157200001472000013720000⟩,
   ⟨17, false, 65436, [], 0x0e7a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p3l10batch0Ok : proved 165 802 3 10 at165p3l10batch0 := by
  apply History.verify_sound (p := prefix3p10u165) prefix3p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at165p3l10a18r65440 : Cell 165 802 3 10 18 false 65440 :=
  at165p3l10batch0Ok.1

theorem at165p3l10a18r65444 : Cell 165 802 3 10 18 false 65444 :=
  at165p3l10batch0Ok.2.1

theorem at165p3l10a18r65436 : Cell 165 802 3 10 18 false 65436 :=
  at165p3l10batch0Ok.2.2.1

private def at165p3l10batch1 : List Branch :=
  [⟨17, false, 65442, [], 0x0d7e187b00001772000016720000157200001472000013720000⟩,
   ⟨17, false, 65446, [], 0x0e7a⟩,
   ⟨17, false, 65438, [], 0x0e7c157a00000f7b00000f7b0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p3l10batch1Ok : proved 165 802 3 10 at165p3l10batch1 := by
  apply History.verify_sound (p := prefix3p10u165) prefix3p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at165p3l10a18r65442 : Cell 165 802 3 10 18 false 65442 :=
  at165p3l10batch1Ok.1

theorem at165p3l10a18r65446 : Cell 165 802 3 10 18 false 65446 :=
  at165p3l10batch1Ok.2.1

theorem at165p3l10a18r65438 : Cell 165 802 3 10 18 false 65438 :=
  at165p3l10batch1Ok.2.2.1

private def at165p3l10batch2 : List Branch :=
  [⟨17, false, 65441, [], 0x0e7e187d0000177d0000167c0000157200001472000013720000⟩,
   ⟨17, false, 65445, [], 0x0d7c157200001472000013720000⟩,
   ⟨17, false, 65437, [], 0x0f7a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p3l10batch2Ok : proved 165 802 3 10 at165p3l10batch2 := by
  apply History.verify_sound (p := prefix3p10u165) prefix3p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at165p3l10a18r65441 : Cell 165 802 3 10 18 false 65441 :=
  at165p3l10batch2Ok.1

theorem at165p3l10a18r65445 : Cell 165 802 3 10 18 false 65445 :=
  at165p3l10batch2Ok.2.1

theorem at165p3l10a18r65437 : Cell 165 802 3 10 18 false 65437 :=
  at165p3l10batch2Ok.2.2.1

private def at165p3l10batch3 : List Branch :=
  [⟨17, false, 65443, [], 0x0c801b7b00001a72000019720000187200001772000016720000157200001472000013720000⟩,
   ⟨17, false, 65435, [], 0x0d7a⟩,
   ⟨17, false, 65439, [], 0x0e7d177b0000107c0000107c0000147a0000137b0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p3l10batch3Ok : proved 165 802 3 10 at165p3l10batch3 := by
  apply History.verify_sound (p := prefix3p10u165) prefix3p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at165p3l10a18r65443 : Cell 165 802 3 10 18 false 65443 :=
  at165p3l10batch3Ok.1

theorem at165p3l10a18r65435 : Cell 165 802 3 10 18 false 65435 :=
  at165p3l10batch3Ok.2.1

theorem at165p3l10a18r65439 : Cell 165 802 3 10 18 false 65439 :=
  at165p3l10batch3Ok.2.2.1

private def at165p3l10batch4 : List Branch :=
  [⟨17, true, 65440, [], 0x0e7e187c0000177d0000167c000015790000147b0000137b0000⟩,
   ⟨17, true, 65444, [], 0x0d7e187200001772000016720000157200001472000013720000⟩,
   ⟨17, true, 65436, [], 0x0e7a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p3l10batch4Ok : proved 165 802 3 10 at165p3l10batch4 := by
  apply History.verify_sound (p := prefix3p10u165) prefix3p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at165p3l10m18r65440 : Cell 165 802 3 10 18 true 65440 :=
  at165p3l10batch4Ok.1

theorem at165p3l10m18r65444 : Cell 165 802 3 10 18 true 65444 :=
  at165p3l10batch4Ok.2.1

theorem at165p3l10m18r65436 : Cell 165 802 3 10 18 true 65436 :=
  at165p3l10batch4Ok.2.2.1

private def at165p3l10batch5 : List Branch :=
  [⟨17, true, 65442, [], 0x0e7e187d0000177d000016720000157200001472000013720000⟩,
   ⟨17, true, 65446, [], 0x0e7a⟩,
   ⟨17, true, 65438, [], 0x0e7d167b00000e7c00000e7c0000137a0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p3l10batch5Ok : proved 165 802 3 10 at165p3l10batch5 := by
  apply History.verify_sound (p := prefix3p10u165) prefix3p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at165p3l10m18r65442 : Cell 165 802 3 10 18 true 65442 :=
  at165p3l10batch5Ok.1

theorem at165p3l10m18r65446 : Cell 165 802 3 10 18 true 65446 :=
  at165p3l10batch5Ok.2.1

theorem at165p3l10m18r65438 : Cell 165 802 3 10 18 true 65438 :=
  at165p3l10batch5Ok.2.2.1

private def at165p3l10batch6 : List Branch :=
  [⟨17, true, 65441, [], 0x0d7f1a7d00000f7e00000f7e0000177d0000167b0000157c0000147a000013720000⟩,
   ⟨17, true, 65445, [], 0x117b13720000⟩,
   ⟨17, true, 65437, [], 0x107a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p3l10batch6Ok : proved 165 802 3 10 at165p3l10batch6 := by
  apply History.verify_sound (p := prefix3p10u165) prefix3p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at165p3l10m18r65441 : Cell 165 802 3 10 18 true 65441 :=
  at165p3l10batch6Ok.1

theorem at165p3l10m18r65445 : Cell 165 802 3 10 18 true 65445 :=
  at165p3l10batch6Ok.2.1

theorem at165p3l10m18r65437 : Cell 165 802 3 10 18 true 65437 :=
  at165p3l10batch6Ok.2.2.1

private def at165p3l10batch7 : List Branch :=
  [⟨17, true, 65443, [], 0x0b811e7d00000b8100000c8000000d7f00000d7f000019720000187200001772000016720000157200001472000013720000⟩,
   ⟨17, true, 65439, [], 0x0e7d167c0000157b0000147b0000137a0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p3l10batch7Ok : proved 165 802 3 10 at165p3l10batch7 := by
  apply History.verify_sound (p := prefix3p10u165) prefix3p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at165p3l10m18r65443 : Cell 165 802 3 10 18 true 65443 :=
  at165p3l10batch7Ok.1

theorem at165p3l10m18r65439 : Cell 165 802 3 10 18 true 65439 :=
  at165p3l10batch7Ok.2.1

end CollatzLocal.Narrow.TwinClaim
end
