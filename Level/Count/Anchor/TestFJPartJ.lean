module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAA

/-! # The unmarked estimate at binary skip 165 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at165p7l10batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0c7e187b00000d7d00000e7c00000e7c0000147a000013710000⟩,
   ⟨17, false, 65444, [], 0x0e7c157100001471000013710000⟩,
   ⟨17, false, 65436, [], 0x0d7a⟩,
   ⟨17, false, 65442, [], 0x0d7d16710000157100001471000013710000⟩,
   ⟨17, false, 65434, [], 0x0d77⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p7l10batch0Ok : proved 165 802 7 10 at165p7l10batch0 := by
  apply History.verify_sound (p := prefix7p10u165) prefix7p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at165p7l10a18r65440 : Cell 165 802 7 10 18 false 65440 :=
  at165p7l10batch0Ok.1

theorem at165p7l10a18r65444 : Cell 165 802 7 10 18 false 65444 :=
  at165p7l10batch0Ok.2.1

theorem at165p7l10a18r65436 : Cell 165 802 7 10 18 false 65436 :=
  at165p7l10batch0Ok.2.2.1

theorem at165p7l10a18r65442 : Cell 165 802 7 10 18 false 65442 :=
  at165p7l10batch0Ok.2.2.2.1

theorem at165p7l10a18r65434 : Cell 165 802 7 10 18 false 65434 :=
  at165p7l10batch0Ok.2.2.2.2.1

private def at165p7l10batch1 : List Branch :=
  [⟨17, false, 65446, [], 0x0d79⟩,
   ⟨17, false, 65438, [], 0x0f79⟩,
   ⟨17, false, 65441, [], 0x0d7d167c0000157900001471000013710000⟩,
   ⟨17, false, 65445, [], 0x0d7b1471000013710000⟩,
   ⟨17, false, 65437, [], 0x0e7a⟩,
   ⟨17, false, 65443, [], 0x0d7d1771000016710000157100001471000013710000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p7l10batch1Ok : proved 165 802 7 10 at165p7l10batch1 := by
  apply History.verify_sound (p := prefix7p10u165) prefix7p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at165p7l10a18r65446 : Cell 165 802 7 10 18 false 65446 :=
  at165p7l10batch1Ok.1

theorem at165p7l10a18r65438 : Cell 165 802 7 10 18 false 65438 :=
  at165p7l10batch1Ok.2.1

theorem at165p7l10a18r65441 : Cell 165 802 7 10 18 false 65441 :=
  at165p7l10batch1Ok.2.2.1

theorem at165p7l10a18r65445 : Cell 165 802 7 10 18 false 65445 :=
  at165p7l10batch1Ok.2.2.2.1

theorem at165p7l10a18r65437 : Cell 165 802 7 10 18 false 65437 :=
  at165p7l10batch1Ok.2.2.2.2.1

theorem at165p7l10a18r65443 : Cell 165 802 7 10 18 false 65443 :=
  at165p7l10batch1Ok.2.2.2.2.2.1

private def at165p7l10batch2 : List Branch :=
  [⟨17, false, 65439, [], 0x0e7b137a0000⟩,
   ⟨17, true, 65440, [], 0x0e7d177c00000e7d0000157b0000147b0000137a0000⟩,
   ⟨17, true, 65444, [], 0x0f7c157100001471000013710000⟩,
   ⟨17, true, 65436, [], 0x0e78⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p7l10batch2Ok : proved 165 802 7 10 at165p7l10batch2 := by
  apply History.verify_sound (p := prefix7p10u165) prefix7p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at165p7l10a18r65439 : Cell 165 802 7 10 18 false 65439 :=
  at165p7l10batch2Ok.1

theorem at165p7l10m18r65440 : Cell 165 802 7 10 18 true 65440 :=
  at165p7l10batch2Ok.2.1

theorem at165p7l10m18r65444 : Cell 165 802 7 10 18 true 65444 :=
  at165p7l10batch2Ok.2.2.1

theorem at165p7l10m18r65436 : Cell 165 802 7 10 18 true 65436 :=
  at165p7l10batch2Ok.2.2.2.1

private def at165p7l10batch3 : List Branch :=
  [⟨17, true, 65442, [], 0x0d7e187c0000117d0000167c0000157100001471000013710000⟩,
   ⟨17, true, 65446, [], 0x0e7a⟩,
   ⟨17, true, 65438, [], 0x107a⟩,
   ⟨17, true, 65441, [], 0x0f7d167a0000157c0000147b000013710000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p7l10batch3Ok : proved 165 802 7 10 at165p7l10batch3 := by
  apply History.verify_sound (p := prefix7p10u165) prefix7p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at165p7l10m18r65442 : Cell 165 802 7 10 18 true 65442 :=
  at165p7l10batch3Ok.1

theorem at165p7l10m18r65446 : Cell 165 802 7 10 18 true 65446 :=
  at165p7l10batch3Ok.2.1

theorem at165p7l10m18r65438 : Cell 165 802 7 10 18 true 65438 :=
  at165p7l10batch3Ok.2.2.1

theorem at165p7l10m18r65441 : Cell 165 802 7 10 18 true 65441 :=
  at165p7l10batch3Ok.2.2.2.1

private def at165p7l10batch4 : List Branch :=
  [⟨17, true, 65445, [], 0x0e7b1471000013710000⟩,
   ⟨17, true, 65437, [], 0x0f78⟩,
   ⟨17, true, 65443, [], 0x0c7f1a7c00000c7f0000187100001771000016710000157100001471000013710000⟩,
   ⟨17, true, 65435, [], 0x0d79⟩,
   ⟨17, true, 65447, [], 0x0d7a⟩,
   ⟨17, true, 65431, [], 0x0b79⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p7l10batch4Ok : proved 165 802 7 10 at165p7l10batch4 := by
  apply History.verify_sound (p := prefix7p10u165) prefix7p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at165p7l10m18r65445 : Cell 165 802 7 10 18 true 65445 :=
  at165p7l10batch4Ok.1

theorem at165p7l10m18r65437 : Cell 165 802 7 10 18 true 65437 :=
  at165p7l10batch4Ok.2.1

theorem at165p7l10m18r65443 : Cell 165 802 7 10 18 true 65443 :=
  at165p7l10batch4Ok.2.2.1

theorem at165p7l10m18r65435 : Cell 165 802 7 10 18 true 65435 :=
  at165p7l10batch4Ok.2.2.2.1

theorem at165p7l10m18r65447 : Cell 165 802 7 10 18 true 65447 :=
  at165p7l10batch4Ok.2.2.2.2.1

theorem at165p7l10m18r65431 : Cell 165 802 7 10 18 true 65431 :=
  at165p7l10batch4Ok.2.2.2.2.2.1

private def at165p7l10batch5 : List Branch :=
  [⟨17, true, 65439, [], 0x0e7c15790000147b0000137b0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p7l10batch5Ok : proved 165 802 7 10 at165p7l10batch5 := by
  apply History.verify_sound (p := prefix7p10u165) prefix7p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at165p7l10m18r65439 : Cell 165 802 7 10 18 true 65439 :=
  at165p7l10batch5Ok.1

end CollatzLocal.Narrow.TwinClaim
end
