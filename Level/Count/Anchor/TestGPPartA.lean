module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixDE

/-! # The unmarked estimate at binary skip 197 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at197p0l10batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0092188800001788000016880000158800001488000013880000⟩,
   ⟨17, false, 65428, [], 0x119116880000158800001488000013880000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p0l10batch0Ok : proved 197 823 0 10 at197p0l10batch0 := by
  apply History.verify_sound (p := prefix0p10u197) prefix0p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at197p0l10a18r65424 : Cell 197 823 0 10 18 false 65424 :=
  at197p0l10batch0Ok.1

theorem at197p0l10a18r65428 : Cell 197 823 0 10 18 false 65428 :=
  at197p0l10batch0Ok.2.1

private def at197p0l10batch1 : List Branch :=
  [⟨17, false, 65420, [], 0x119116880000158800001488000013880000⟩,
   ⟨17, false, 65426, [], 0x0092188800001788000016880000158800001488000013880000⟩,
   ⟨17, false, 65418, [], 0x0f8d⟩,
   ⟨17, false, 65430, [], 0x0e8e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p0l10batch1Ok : proved 197 823 0 10 at197p0l10batch1 := by
  apply History.verify_sound (p := prefix0p10u197) prefix0p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at197p0l10a18r65420 : Cell 197 823 0 10 18 false 65420 :=
  at197p0l10batch1Ok.1

theorem at197p0l10a18r65426 : Cell 197 823 0 10 18 false 65426 :=
  at197p0l10batch1Ok.2.1

theorem at197p0l10a18r65418 : Cell 197 823 0 10 18 false 65418 :=
  at197p0l10batch1Ok.2.2.1

theorem at197p0l10a18r65430 : Cell 197 823 0 10 18 false 65430 :=
  at197p0l10batch1Ok.2.2.2.1

private def at197p0l10batch2 : List Branch :=
  [⟨17, false, 65422, [], 0x0092188800001788000016880000158800001488000013880000⟩,
   ⟨17, false, 65438, [], 0x1088⟩,
   ⟨17, false, 65425, [], 0x0092188800001788000016880000158800001488000013880000⟩,
   ⟨17, false, 65429, [], 0x108e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p0l10batch2Ok : proved 197 823 0 10 at197p0l10batch2 := by
  apply History.verify_sound (p := prefix0p10u197) prefix0p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at197p0l10a18r65422 : Cell 197 823 0 10 18 false 65422 :=
  at197p0l10batch2Ok.1

theorem at197p0l10a18r65438 : Cell 197 823 0 10 18 false 65438 :=
  at197p0l10batch2Ok.2.1

theorem at197p0l10a18r65425 : Cell 197 823 0 10 18 false 65425 :=
  at197p0l10batch2Ok.2.2.1

theorem at197p0l10a18r65429 : Cell 197 823 0 10 18 false 65429 :=
  at197p0l10batch2Ok.2.2.2.1

private def at197p0l10batch3 : List Branch :=
  [⟨17, false, 65421, [], 0x00921b8800001a88000019880000188800001788000016880000158800001488000013880000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p0l10batch3Ok : proved 197 823 0 10 at197p0l10batch3 := by
  apply History.verify_sound (p := prefix0p10u197) prefix0p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at197p0l10a18r65421 : Cell 197 823 0 10 18 false 65421 :=
  at197p0l10batch3Ok.1

private def at197p0l10batch4 : List Branch :=
  [⟨17, false, 65427, [], 0x00921b8800001a88000019880000188800001788000016880000158800001488000013880000⟩,
   ⟨17, false, 65419, [], 0x0f901488000013880000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p0l10batch4Ok : proved 197 823 0 10 at197p0l10batch4 := by
  apply History.verify_sound (p := prefix0p10u197) prefix0p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at197p0l10a18r65427 : Cell 197 823 0 10 18 false 65427 :=
  at197p0l10batch4Ok.1

theorem at197p0l10a18r65419 : Cell 197 823 0 10 18 false 65419 :=
  at197p0l10batch4Ok.2.1

private def at197p0l10batch5 : List Branch :=
  [⟨17, false, 65423, [], 0x0092188800001788000016880000158800001488000013880000⟩,
   ⟨17, true, 65424, [], 0x00921a88000019880000188800001788000016880000158800001488000013880000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p0l10batch5Ok : proved 197 823 0 10 at197p0l10batch5 := by
  apply History.verify_sound (p := prefix0p10u197) prefix0p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at197p0l10a18r65423 : Cell 197 823 0 10 18 false 65423 :=
  at197p0l10batch5Ok.1

theorem at197p0l10m18r65424 : Cell 197 823 0 10 18 true 65424 :=
  at197p0l10batch5Ok.2.1

private def at197p0l10batch6 : List Branch :=
  [⟨17, true, 65428, [], 0x0092188800001788000016880000158800001488000013880000⟩,
   ⟨17, true, 65420, [], 0x009219880000188800001788000016880000158800001488000013880000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p0l10batch6Ok : proved 197 823 0 10 at197p0l10batch6 := by
  apply History.verify_sound (p := prefix0p10u197) prefix0p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at197p0l10m18r65428 : Cell 197 823 0 10 18 true 65428 :=
  at197p0l10batch6Ok.1

theorem at197p0l10m18r65420 : Cell 197 823 0 10 18 true 65420 :=
  at197p0l10batch6Ok.2.1

private def at197p0l10batch7 : List Branch :=
  [⟨17, true, 65426, [], 0x009219880000188800001788000016880000158800001488000013880000⟩,
   ⟨17, true, 65418, [], 0x0f8e⟩,
   ⟨17, true, 65430, [], 0x0f8c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p0l10batch7Ok : proved 197 823 0 10 at197p0l10batch7 := by
  apply History.verify_sound (p := prefix0p10u197) prefix0p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at197p0l10m18r65426 : Cell 197 823 0 10 18 true 65426 :=
  at197p0l10batch7Ok.1

theorem at197p0l10m18r65418 : Cell 197 823 0 10 18 true 65418 :=
  at197p0l10batch7Ok.2.1

theorem at197p0l10m18r65430 : Cell 197 823 0 10 18 true 65430 :=
  at197p0l10batch7Ok.2.2.1

private def at197p0l10batch8 : List Branch :=
  [⟨17, true, 65422, [], 0x009219880000188800001788000016880000158800001488000013880000⟩,
   ⟨17, true, 65425, [], 0x009219880000188800001788000016880000158800001488000013880000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p0l10batch8Ok : proved 197 823 0 10 at197p0l10batch8 := by
  apply History.verify_sound (p := prefix0p10u197) prefix0p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at197p0l10m18r65422 : Cell 197 823 0 10 18 true 65422 :=
  at197p0l10batch8Ok.1

theorem at197p0l10m18r65425 : Cell 197 823 0 10 18 true 65425 :=
  at197p0l10batch8Ok.2.1

private def at197p0l10batch9 : List Branch :=
  [⟨17, true, 65417, [], 0x0e8f13880000⟩,
   ⟨17, true, 65429, [], 0x0e90158800001488000013880000⟩,
   ⟨17, true, 65421, [], 0x0092188800001788000016880000158800001488000013880000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p0l10batch9Ok : proved 197 823 0 10 at197p0l10batch9 := by
  apply History.verify_sound (p := prefix0p10u197) prefix0p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at197p0l10m18r65417 : Cell 197 823 0 10 18 true 65417 :=
  at197p0l10batch9Ok.1

theorem at197p0l10m18r65429 : Cell 197 823 0 10 18 true 65429 :=
  at197p0l10batch9Ok.2.1

theorem at197p0l10m18r65421 : Cell 197 823 0 10 18 true 65421 :=
  at197p0l10batch9Ok.2.2.1

private def at197p0l10batch10 : List Branch :=
  [⟨17, true, 65427, [], 0x0092188800001788000016880000158800001488000013880000⟩,
   ⟨17, true, 65419, [], 0x118f13880000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p0l10batch10Ok : proved 197 823 0 10 at197p0l10batch10 := by
  apply History.verify_sound (p := prefix0p10u197) prefix0p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at197p0l10m18r65427 : Cell 197 823 0 10 18 true 65427 :=
  at197p0l10batch10Ok.1

theorem at197p0l10m18r65419 : Cell 197 823 0 10 18 true 65419 :=
  at197p0l10batch10Ok.2.1

private def at197p0l10batch11 : List Branch :=
  [⟨17, true, 65423, [], 0x00921a88000019880000188800001788000016880000158800001488000013880000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p0l10batch11Ok : proved 197 823 0 10 at197p0l10batch11 := by
  apply History.verify_sound (p := prefix0p10u197) prefix0p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at197p0l10m18r65423 : Cell 197 823 0 10 18 true 65423 :=
  at197p0l10batch11Ok.1

end CollatzLocal.Narrow.TwinClaim
end
