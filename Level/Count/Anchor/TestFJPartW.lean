module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixCH
public import Level.Count.Angles.PrefixCI

/-! # The unmarked estimate at binary skip 165 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at165p20l10batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0e7a⟩,
   ⟨17, false, 65444, [], 0x0e7a⟩,
   ⟨17, false, 65442, [], 0x0b7e187100001771000016710000157100001471000013710000⟩,
   ⟨17, false, 65446, [], 0x0c7a⟩,
   ⟨17, false, 65438, [], 0x0c7a⟩,
   ⟨17, false, 65441, [], 0x0e7a⟩,
   ⟨17, false, 65445, [], 0x0d7a⟩,
   ⟨17, false, 65437, [], 0x0e75⟩,
   ⟨17, false, 65443, [], 0x0d7b13710000⟩,
   ⟨17, false, 65439, [], 0x0d79⟩,
   ⟨17, true, 65440, [], 0x0f7a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p20l10batch0Ok : proved 165 802 20 10 at165p20l10batch0 := by
  apply History.verify_sound (p := prefix20p10u165) prefix20p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at165p20l10a18r65440 : Cell 165 802 20 10 18 false 65440 :=
  at165p20l10batch0Ok.1

theorem at165p20l10a18r65444 : Cell 165 802 20 10 18 false 65444 :=
  at165p20l10batch0Ok.2.1

theorem at165p20l10a18r65442 : Cell 165 802 20 10 18 false 65442 :=
  at165p20l10batch0Ok.2.2.1

theorem at165p20l10a18r65446 : Cell 165 802 20 10 18 false 65446 :=
  at165p20l10batch0Ok.2.2.2.1

theorem at165p20l10a18r65438 : Cell 165 802 20 10 18 false 65438 :=
  at165p20l10batch0Ok.2.2.2.2.1

theorem at165p20l10a18r65441 : Cell 165 802 20 10 18 false 65441 :=
  at165p20l10batch0Ok.2.2.2.2.2.1

theorem at165p20l10a18r65445 : Cell 165 802 20 10 18 false 65445 :=
  at165p20l10batch0Ok.2.2.2.2.2.2.1

theorem at165p20l10a18r65437 : Cell 165 802 20 10 18 false 65437 :=
  at165p20l10batch0Ok.2.2.2.2.2.2.2.1

theorem at165p20l10a18r65443 : Cell 165 802 20 10 18 false 65443 :=
  at165p20l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at165p20l10a18r65439 : Cell 165 802 20 10 18 false 65439 :=
  at165p20l10batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at165p20l10m18r65440 : Cell 165 802 20 10 18 true 65440 :=
  at165p20l10batch0Ok.2.2.2.2.2.2.2.2.2.2.1

private def at165p20l10batch1 : List Branch :=
  [⟨17, true, 65444, [], 0x0c7d16710000157100001471000013710000⟩,
   ⟨17, true, 65442, [], 0x09821f7b00000a8100000a8100000a8000000b7f00000b7f00000c7e0000187100001771000016710000157100001471000013710000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p20l10batch1Ok : proved 165 802 20 10 at165p20l10batch1 := by
  apply History.verify_sound (p := prefix20p10u165) prefix20p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at165p20l10m18r65444 : Cell 165 802 20 10 18 true 65444 :=
  at165p20l10batch1Ok.1

theorem at165p20l10m18r65442 : Cell 165 802 20 10 18 true 65442 :=
  at165p20l10batch1Ok.2.1

private def at165p20l10batch2 : List Branch :=
  [⟨17, true, 65446, [], 0x0e79⟩,
   ⟨17, true, 65438, [], 0x0d79⟩,
   ⟨17, true, 65441, [], 0x0d7c16710000157100001471000013710000⟩,
   ⟨17, true, 65445, [], 0x0d7b1471000013710000⟩,
   ⟨17, true, 65437, [], 0x0c7a⟩,
   ⟨17, true, 65443, [], 0x0f7b1471000013710000⟩,
   ⟨17, true, 65447, [], 0x0c7a⟩,
   ⟨17, true, 65439, [], 0x0e7a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p20l10batch2Ok : proved 165 802 20 10 at165p20l10batch2 := by
  apply History.verify_sound (p := prefix20p10u165) prefix20p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at165p20l10m18r65446 : Cell 165 802 20 10 18 true 65446 :=
  at165p20l10batch2Ok.1

theorem at165p20l10m18r65438 : Cell 165 802 20 10 18 true 65438 :=
  at165p20l10batch2Ok.2.1

theorem at165p20l10m18r65441 : Cell 165 802 20 10 18 true 65441 :=
  at165p20l10batch2Ok.2.2.1

theorem at165p20l10m18r65445 : Cell 165 802 20 10 18 true 65445 :=
  at165p20l10batch2Ok.2.2.2.1

theorem at165p20l10m18r65437 : Cell 165 802 20 10 18 true 65437 :=
  at165p20l10batch2Ok.2.2.2.2.1

theorem at165p20l10m18r65443 : Cell 165 802 20 10 18 true 65443 :=
  at165p20l10batch2Ok.2.2.2.2.2.1

theorem at165p20l10m18r65447 : Cell 165 802 20 10 18 true 65447 :=
  at165p20l10batch2Ok.2.2.2.2.2.2.1

theorem at165p20l10m18r65439 : Cell 165 802 20 10 18 true 65439 :=
  at165p20l10batch2Ok.2.2.2.2.2.2.2.1

private def at165p21l10batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0d7a⟩,
   ⟨17, false, 65444, [], 0x0e79⟩,
   ⟨17, false, 65442, [], 0x0d7b13710000⟩,
   ⟨17, false, 65446, [], 0x0c79⟩,
   ⟨17, false, 65438, [], 0x0c79⟩,
   ⟨17, false, 65441, [], 0x0d7b1471000013710000⟩,
   ⟨17, false, 65445, [], 0x0d78⟩,
   ⟨17, false, 65437, [], 0x0c7a⟩,
   ⟨17, false, 65443, [], 0x0e7a13710000⟩,
   ⟨17, false, 65439, [], 0x0d7a⟩,
   ⟨17, true, 65440, [], 0x0e7a⟩,
   ⟨17, true, 65444, [], 0x0e7b13710000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p21l10batch0Ok : proved 165 802 21 10 at165p21l10batch0 := by
  apply History.verify_sound (p := prefix21p10u165) prefix21p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at165p21l10a18r65440 : Cell 165 802 21 10 18 false 65440 :=
  at165p21l10batch0Ok.1

theorem at165p21l10a18r65444 : Cell 165 802 21 10 18 false 65444 :=
  at165p21l10batch0Ok.2.1

theorem at165p21l10a18r65442 : Cell 165 802 21 10 18 false 65442 :=
  at165p21l10batch0Ok.2.2.1

theorem at165p21l10a18r65446 : Cell 165 802 21 10 18 false 65446 :=
  at165p21l10batch0Ok.2.2.2.1

theorem at165p21l10a18r65438 : Cell 165 802 21 10 18 false 65438 :=
  at165p21l10batch0Ok.2.2.2.2.1

theorem at165p21l10a18r65441 : Cell 165 802 21 10 18 false 65441 :=
  at165p21l10batch0Ok.2.2.2.2.2.1

theorem at165p21l10a18r65445 : Cell 165 802 21 10 18 false 65445 :=
  at165p21l10batch0Ok.2.2.2.2.2.2.1

theorem at165p21l10a18r65437 : Cell 165 802 21 10 18 false 65437 :=
  at165p21l10batch0Ok.2.2.2.2.2.2.2.1

theorem at165p21l10a18r65443 : Cell 165 802 21 10 18 false 65443 :=
  at165p21l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at165p21l10a18r65439 : Cell 165 802 21 10 18 false 65439 :=
  at165p21l10batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at165p21l10m18r65440 : Cell 165 802 21 10 18 true 65440 :=
  at165p21l10batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at165p21l10m18r65444 : Cell 165 802 21 10 18 true 65444 :=
  at165p21l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

private def at165p21l10batch1 : List Branch :=
  [⟨17, true, 65442, [], 0x0f7b1471000013710000⟩,
   ⟨17, true, 65446, [], 0x0d7a⟩,
   ⟨17, true, 65438, [], 0x0d7a⟩,
   ⟨17, true, 65441, [], 0x0e7b1471000013710000⟩,
   ⟨17, true, 65445, [], 0x0e7a⟩,
   ⟨17, true, 65437, [], 0x0d77⟩,
   ⟨17, true, 65443, [], 0x0f7b13710000⟩,
   ⟨17, true, 65447, [], 0x0c7a⟩,
   ⟨17, true, 65439, [], 0x0e79⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p21l10batch1Ok : proved 165 802 21 10 at165p21l10batch1 := by
  apply History.verify_sound (p := prefix21p10u165) prefix21p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at165p21l10m18r65442 : Cell 165 802 21 10 18 true 65442 :=
  at165p21l10batch1Ok.1

theorem at165p21l10m18r65446 : Cell 165 802 21 10 18 true 65446 :=
  at165p21l10batch1Ok.2.1

theorem at165p21l10m18r65438 : Cell 165 802 21 10 18 true 65438 :=
  at165p21l10batch1Ok.2.2.1

theorem at165p21l10m18r65441 : Cell 165 802 21 10 18 true 65441 :=
  at165p21l10batch1Ok.2.2.2.1

theorem at165p21l10m18r65445 : Cell 165 802 21 10 18 true 65445 :=
  at165p21l10batch1Ok.2.2.2.2.1

theorem at165p21l10m18r65437 : Cell 165 802 21 10 18 true 65437 :=
  at165p21l10batch1Ok.2.2.2.2.2.1

theorem at165p21l10m18r65443 : Cell 165 802 21 10 18 true 65443 :=
  at165p21l10batch1Ok.2.2.2.2.2.2.1

theorem at165p21l10m18r65447 : Cell 165 802 21 10 18 true 65447 :=
  at165p21l10batch1Ok.2.2.2.2.2.2.2.1

theorem at165p21l10m18r65439 : Cell 165 802 21 10 18 true 65439 :=
  at165p21l10batch1Ok.2.2.2.2.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
