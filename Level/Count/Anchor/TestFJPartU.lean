module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBA
public import Level.Count.Angles.PrefixBB

/-! # The unmarked estimate at binary skip 165 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at165p16l10batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0e7a⟩,
   ⟨17, false, 65444, [], 0x0c7d16710000157100001471000013710000⟩,
   ⟨17, false, 65442, [], 0x0e7b13710000⟩,
   ⟨17, false, 65446, [], 0x0d78⟩,
   ⟨17, false, 65438, [], 0x0d79⟩,
   ⟨17, false, 65441, [], 0x0e7b13710000⟩,
   ⟨17, false, 65445, [], 0x0d7a⟩,
   ⟨17, false, 65437, [], 0x0c7a⟩,
   ⟨17, false, 65443, [], 0x0e7b1471000013710000⟩,
   ⟨17, false, 65439, [], 0x0e7a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p16l10batch0Ok : proved 165 802 16 10 at165p16l10batch0 := by
  apply History.verify_sound (p := prefix16p10u165) prefix16p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at165p16l10a18r65440 : Cell 165 802 16 10 18 false 65440 :=
  at165p16l10batch0Ok.1

theorem at165p16l10a18r65444 : Cell 165 802 16 10 18 false 65444 :=
  at165p16l10batch0Ok.2.1

theorem at165p16l10a18r65442 : Cell 165 802 16 10 18 false 65442 :=
  at165p16l10batch0Ok.2.2.1

theorem at165p16l10a18r65446 : Cell 165 802 16 10 18 false 65446 :=
  at165p16l10batch0Ok.2.2.2.1

theorem at165p16l10a18r65438 : Cell 165 802 16 10 18 false 65438 :=
  at165p16l10batch0Ok.2.2.2.2.1

theorem at165p16l10a18r65441 : Cell 165 802 16 10 18 false 65441 :=
  at165p16l10batch0Ok.2.2.2.2.2.1

theorem at165p16l10a18r65445 : Cell 165 802 16 10 18 false 65445 :=
  at165p16l10batch0Ok.2.2.2.2.2.2.1

theorem at165p16l10a18r65437 : Cell 165 802 16 10 18 false 65437 :=
  at165p16l10batch0Ok.2.2.2.2.2.2.2.1

theorem at165p16l10a18r65443 : Cell 165 802 16 10 18 false 65443 :=
  at165p16l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at165p16l10a18r65439 : Cell 165 802 16 10 18 false 65439 :=
  at165p16l10batch0Ok.2.2.2.2.2.2.2.2.2.1

private def at165p16l10batch1 : List Branch :=
  [⟨17, true, 65440, [], 0x0d7c157100001471000013710000⟩,
   ⟨17, true, 65444, [], 0x0f7b1471000013710000⟩,
   ⟨17, true, 65442, [], 0x0d7d1771000016710000157100001471000013710000⟩,
   ⟨17, true, 65446, [], 0x0e7a⟩,
   ⟨17, true, 65438, [], 0x0d7a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p16l10batch1Ok : proved 165 802 16 10 at165p16l10batch1 := by
  apply History.verify_sound (p := prefix16p10u165) prefix16p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at165p16l10m18r65440 : Cell 165 802 16 10 18 true 65440 :=
  at165p16l10batch1Ok.1

theorem at165p16l10m18r65444 : Cell 165 802 16 10 18 true 65444 :=
  at165p16l10batch1Ok.2.1

theorem at165p16l10m18r65442 : Cell 165 802 16 10 18 true 65442 :=
  at165p16l10batch1Ok.2.2.1

theorem at165p16l10m18r65446 : Cell 165 802 16 10 18 true 65446 :=
  at165p16l10batch1Ok.2.2.2.1

theorem at165p16l10m18r65438 : Cell 165 802 16 10 18 true 65438 :=
  at165p16l10batch1Ok.2.2.2.2.1

private def at165p16l10batch2 : List Branch :=
  [⟨17, true, 65441, [], 0x0e7c157100001471000013710000⟩,
   ⟨17, true, 65445, [], 0x0f7a⟩,
   ⟨17, true, 65437, [], 0x0d79⟩,
   ⟨17, true, 65443, [], 0x0e7c157100001471000013710000⟩,
   ⟨17, true, 65447, [], 0x0c7a⟩,
   ⟨17, true, 65439, [], 0x0f79⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p16l10batch2Ok : proved 165 802 16 10 at165p16l10batch2 := by
  apply History.verify_sound (p := prefix16p10u165) prefix16p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at165p16l10m18r65441 : Cell 165 802 16 10 18 true 65441 :=
  at165p16l10batch2Ok.1

theorem at165p16l10m18r65445 : Cell 165 802 16 10 18 true 65445 :=
  at165p16l10batch2Ok.2.1

theorem at165p16l10m18r65437 : Cell 165 802 16 10 18 true 65437 :=
  at165p16l10batch2Ok.2.2.1

theorem at165p16l10m18r65443 : Cell 165 802 16 10 18 true 65443 :=
  at165p16l10batch2Ok.2.2.2.1

theorem at165p16l10m18r65447 : Cell 165 802 16 10 18 true 65447 :=
  at165p16l10batch2Ok.2.2.2.2.1

theorem at165p16l10m18r65439 : Cell 165 802 16 10 18 true 65439 :=
  at165p16l10batch2Ok.2.2.2.2.2.1

private def at165p17l10batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0f79⟩,
   ⟨17, false, 65444, [], 0x0e7a⟩,
   ⟨17, false, 65442, [], 0x0d7c157100001471000013710000⟩,
   ⟨17, false, 65446, [], 0x0c7a⟩,
   ⟨17, false, 65438, [], 0x0d7a⟩,
   ⟨17, false, 65441, [], 0x0c7c16710000157100001471000013710000⟩,
   ⟨17, false, 65445, [], 0x0d79⟩,
   ⟨17, false, 65437, [], 0x0c7a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p17l10batch0Ok : proved 165 802 17 10 at165p17l10batch0 := by
  apply History.verify_sound (p := prefix17p10u165) prefix17p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at165p17l10a18r65440 : Cell 165 802 17 10 18 false 65440 :=
  at165p17l10batch0Ok.1

theorem at165p17l10a18r65444 : Cell 165 802 17 10 18 false 65444 :=
  at165p17l10batch0Ok.2.1

theorem at165p17l10a18r65442 : Cell 165 802 17 10 18 false 65442 :=
  at165p17l10batch0Ok.2.2.1

theorem at165p17l10a18r65446 : Cell 165 802 17 10 18 false 65446 :=
  at165p17l10batch0Ok.2.2.2.1

theorem at165p17l10a18r65438 : Cell 165 802 17 10 18 false 65438 :=
  at165p17l10batch0Ok.2.2.2.2.1

theorem at165p17l10a18r65441 : Cell 165 802 17 10 18 false 65441 :=
  at165p17l10batch0Ok.2.2.2.2.2.1

theorem at165p17l10a18r65445 : Cell 165 802 17 10 18 false 65445 :=
  at165p17l10batch0Ok.2.2.2.2.2.2.1

theorem at165p17l10a18r65437 : Cell 165 802 17 10 18 false 65437 :=
  at165p17l10batch0Ok.2.2.2.2.2.2.2.1

private def at165p17l10batch1 : List Branch :=
  [⟨17, false, 65443, [], 0x0c7c16710000157100001471000013710000⟩,
   ⟨17, false, 65439, [], 0x0d7a⟩,
   ⟨17, true, 65440, [], 0x0e7b1471000013710000⟩,
   ⟨17, true, 65444, [], 0x0d7c157100001471000013710000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p17l10batch1Ok : proved 165 802 17 10 at165p17l10batch1 := by
  apply History.verify_sound (p := prefix17p10u165) prefix17p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at165p17l10a18r65443 : Cell 165 802 17 10 18 false 65443 :=
  at165p17l10batch1Ok.1

theorem at165p17l10a18r65439 : Cell 165 802 17 10 18 false 65439 :=
  at165p17l10batch1Ok.2.1

theorem at165p17l10m18r65440 : Cell 165 802 17 10 18 true 65440 :=
  at165p17l10batch1Ok.2.2.1

theorem at165p17l10m18r65444 : Cell 165 802 17 10 18 true 65444 :=
  at165p17l10batch1Ok.2.2.2.1

private def at165p17l10batch2 : List Branch :=
  [⟨17, true, 65442, [], 0x0e7c157100001471000013710000⟩,
   ⟨17, true, 65446, [], 0x0d7a⟩,
   ⟨17, true, 65438, [], 0x0e79⟩,
   ⟨17, true, 65441, [], 0x0e7c1471000013710000⟩,
   ⟨17, true, 65445, [], 0x0e7b13710000⟩,
   ⟨17, true, 65437, [], 0x0c7a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p17l10batch2Ok : proved 165 802 17 10 at165p17l10batch2 := by
  apply History.verify_sound (p := prefix17p10u165) prefix17p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at165p17l10m18r65442 : Cell 165 802 17 10 18 true 65442 :=
  at165p17l10batch2Ok.1

theorem at165p17l10m18r65446 : Cell 165 802 17 10 18 true 65446 :=
  at165p17l10batch2Ok.2.1

theorem at165p17l10m18r65438 : Cell 165 802 17 10 18 true 65438 :=
  at165p17l10batch2Ok.2.2.1

theorem at165p17l10m18r65441 : Cell 165 802 17 10 18 true 65441 :=
  at165p17l10batch2Ok.2.2.2.1

theorem at165p17l10m18r65445 : Cell 165 802 17 10 18 true 65445 :=
  at165p17l10batch2Ok.2.2.2.2.1

theorem at165p17l10m18r65437 : Cell 165 802 17 10 18 true 65437 :=
  at165p17l10batch2Ok.2.2.2.2.2.1

private def at165p17l10batch3 : List Branch :=
  [⟨17, true, 65443, [], 0x0d7d1771000016710000157100001471000013710000⟩,
   ⟨17, true, 65447, [], 0x0d79⟩,
   ⟨17, true, 65439, [], 0x0e7a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p17l10batch3Ok : proved 165 802 17 10 at165p17l10batch3 := by
  apply History.verify_sound (p := prefix17p10u165) prefix17p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at165p17l10m18r65443 : Cell 165 802 17 10 18 true 65443 :=
  at165p17l10batch3Ok.1

theorem at165p17l10m18r65447 : Cell 165 802 17 10 18 true 65447 :=
  at165p17l10batch3Ok.2.1

theorem at165p17l10m18r65439 : Cell 165 802 17 10 18 true 65439 :=
  at165p17l10batch3Ok.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
