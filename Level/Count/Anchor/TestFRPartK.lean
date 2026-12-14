module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAF
public import Level.Count.Angles.PrefixAJ

/-! # The unmarked estimate at binary skip 173 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at173p8l10batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0d801476000013760000⟩,
   ⟨17, false, 65436, [], 0x0d81157e00000e80000013760000⟩,
   ⟨17, false, 65442, [], 0x0f7b⟩,
   ⟨17, false, 65434, [], 0x0d7f⟩,
   ⟨17, false, 65438, [], 0x0e8013760000⟩,
   ⟨17, false, 65441, [], 0x0d7f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p8l10batch0Ok : proved 173 802 8 10 at173p8l10batch0 := by
  apply History.verify_sound (p := prefix8p10u173) prefix8p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at173p8l10a18r65440 : Cell 173 802 8 10 18 false 65440 :=
  at173p8l10batch0Ok.1

theorem at173p8l10a18r65436 : Cell 173 802 8 10 18 false 65436 :=
  at173p8l10batch0Ok.2.1

theorem at173p8l10a18r65442 : Cell 173 802 8 10 18 false 65442 :=
  at173p8l10batch0Ok.2.2.1

theorem at173p8l10a18r65434 : Cell 173 802 8 10 18 false 65434 :=
  at173p8l10batch0Ok.2.2.2.1

theorem at173p8l10a18r65438 : Cell 173 802 8 10 18 false 65438 :=
  at173p8l10batch0Ok.2.2.2.2.1

theorem at173p8l10a18r65441 : Cell 173 802 8 10 18 false 65441 :=
  at173p8l10batch0Ok.2.2.2.2.2.1

private def at173p8l10batch1 : List Branch :=
  [⟨17, false, 65437, [], 0x0c82177f00000c820000157600001476000013760000⟩,
   ⟨17, false, 65435, [], 0x0d80137e0000⟩,
   ⟨17, false, 65439, [], 0x0d8013760000⟩,
   ⟨17, true, 65440, [], 0x0e801476000013760000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p8l10batch1Ok : proved 173 802 8 10 at173p8l10batch1 := by
  apply History.verify_sound (p := prefix8p10u173) prefix8p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at173p8l10a18r65437 : Cell 173 802 8 10 18 false 65437 :=
  at173p8l10batch1Ok.1

theorem at173p8l10a18r65435 : Cell 173 802 8 10 18 false 65435 :=
  at173p8l10batch1Ok.2.1

theorem at173p8l10a18r65439 : Cell 173 802 8 10 18 false 65439 :=
  at173p8l10batch1Ok.2.2.1

theorem at173p8l10m18r65440 : Cell 173 802 8 10 18 true 65440 :=
  at173p8l10batch1Ok.2.2.2.1

private def at173p8l10batch2 : List Branch :=
  [⟨17, true, 65436, [], 0x0d81167f00000d8100000f800000137e0000⟩,
   ⟨17, true, 65434, [], 0x0e7f⟩,
   ⟨17, true, 65438, [], 0x0e81157600001476000013760000⟩,
   ⟨17, true, 65441, [], 0x0e7f⟩,
   ⟨17, true, 65433, [], 0x0d7f⟩,
   ⟨17, true, 65437, [], 0x0d82178000000e8100000e8100001480000013760000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p8l10batch2Ok : proved 173 802 8 10 at173p8l10batch2 := by
  apply History.verify_sound (p := prefix8p10u173) prefix8p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at173p8l10m18r65436 : Cell 173 802 8 10 18 true 65436 :=
  at173p8l10batch2Ok.1

theorem at173p8l10m18r65434 : Cell 173 802 8 10 18 true 65434 :=
  at173p8l10batch2Ok.2.1

theorem at173p8l10m18r65438 : Cell 173 802 8 10 18 true 65438 :=
  at173p8l10batch2Ok.2.2.1

theorem at173p8l10m18r65441 : Cell 173 802 8 10 18 true 65441 :=
  at173p8l10batch2Ok.2.2.2.1

theorem at173p8l10m18r65433 : Cell 173 802 8 10 18 true 65433 :=
  at173p8l10batch2Ok.2.2.2.2.1

theorem at173p8l10m18r65437 : Cell 173 802 8 10 18 true 65437 :=
  at173p8l10batch2Ok.2.2.2.2.2.1

private def at173p8l10batch3 : List Branch :=
  [⟨17, true, 65435, [], 0x0e80147d00000e800000⟩,
   ⟨17, true, 65439, [], 0x0c8216760000157600001476000013760000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p8l10batch3Ok : proved 173 802 8 10 at173p8l10batch3 := by
  apply History.verify_sound (p := prefix8p10u173) prefix8p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at173p8l10m18r65435 : Cell 173 802 8 10 18 true 65435 :=
  at173p8l10batch3Ok.1

theorem at173p8l10m18r65439 : Cell 173 802 8 10 18 true 65439 :=
  at173p8l10batch3Ok.2.1

private def at173p9l10batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0e7f⟩,
   ⟨17, false, 65436, [], 0x0f7f⟩,
   ⟨17, false, 65442, [], 0x0c7f⟩,
   ⟨17, false, 65434, [], 0x0f7d⟩,
   ⟨17, false, 65438, [], 0x0c81157600001476000013760000⟩,
   ⟨17, false, 65441, [], 0x0d7f⟩,
   ⟨17, false, 65437, [], 0x0e8013760000⟩,
   ⟨17, false, 65435, [], 0x0e7f⟩,
   ⟨17, false, 65439, [], 0x0d801476000013760000⟩,
   ⟨17, true, 65440, [], 0x0f7f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p9l10batch0Ok : proved 173 802 9 10 at173p9l10batch0 := by
  apply History.verify_sound (p := prefix9p10u173) prefix9p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at173p9l10a18r65440 : Cell 173 802 9 10 18 false 65440 :=
  at173p9l10batch0Ok.1

theorem at173p9l10a18r65436 : Cell 173 802 9 10 18 false 65436 :=
  at173p9l10batch0Ok.2.1

theorem at173p9l10a18r65442 : Cell 173 802 9 10 18 false 65442 :=
  at173p9l10batch0Ok.2.2.1

theorem at173p9l10a18r65434 : Cell 173 802 9 10 18 false 65434 :=
  at173p9l10batch0Ok.2.2.2.1

theorem at173p9l10a18r65438 : Cell 173 802 9 10 18 false 65438 :=
  at173p9l10batch0Ok.2.2.2.2.1

theorem at173p9l10a18r65441 : Cell 173 802 9 10 18 false 65441 :=
  at173p9l10batch0Ok.2.2.2.2.2.1

theorem at173p9l10a18r65437 : Cell 173 802 9 10 18 false 65437 :=
  at173p9l10batch0Ok.2.2.2.2.2.2.1

theorem at173p9l10a18r65435 : Cell 173 802 9 10 18 false 65435 :=
  at173p9l10batch0Ok.2.2.2.2.2.2.2.1

theorem at173p9l10a18r65439 : Cell 173 802 9 10 18 false 65439 :=
  at173p9l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at173p9l10m18r65440 : Cell 173 802 9 10 18 true 65440 :=
  at173p9l10batch0Ok.2.2.2.2.2.2.2.2.2.1

private def at173p9l10batch1 : List Branch :=
  [⟨17, true, 65436, [], 0x0e80147f00000e800000⟩,
   ⟨17, true, 65434, [], 0x0e7f⟩,
   ⟨17, true, 65438, [], 0x0c821780000016760000157600001476000013760000⟩,
   ⟨17, true, 65441, [], 0x0f7e⟩,
   ⟨17, true, 65433, [], 0x0e7d⟩,
   ⟨17, true, 65437, [], 0x0d811476000013760000⟩,
   ⟨17, true, 65435, [], 0x0f7f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p9l10batch1Ok : proved 173 802 9 10 at173p9l10batch1 := by
  apply History.verify_sound (p := prefix9p10u173) prefix9p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at173p9l10m18r65436 : Cell 173 802 9 10 18 true 65436 :=
  at173p9l10batch1Ok.1

theorem at173p9l10m18r65434 : Cell 173 802 9 10 18 true 65434 :=
  at173p9l10batch1Ok.2.1

theorem at173p9l10m18r65438 : Cell 173 802 9 10 18 true 65438 :=
  at173p9l10batch1Ok.2.2.1

theorem at173p9l10m18r65441 : Cell 173 802 9 10 18 true 65441 :=
  at173p9l10batch1Ok.2.2.2.1

theorem at173p9l10m18r65433 : Cell 173 802 9 10 18 true 65433 :=
  at173p9l10batch1Ok.2.2.2.2.1

theorem at173p9l10m18r65437 : Cell 173 802 9 10 18 true 65437 :=
  at173p9l10batch1Ok.2.2.2.2.2.1

theorem at173p9l10m18r65435 : Cell 173 802 9 10 18 true 65435 :=
  at173p9l10batch1Ok.2.2.2.2.2.2.1

private def at173p9l10batch2 : List Branch :=
  [⟨17, true, 65439, [], 0x0e8013760000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p9l10batch2Ok : proved 173 802 9 10 at173p9l10batch2 := by
  apply History.verify_sound (p := prefix9p10u173) prefix9p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at173p9l10m18r65439 : Cell 173 802 9 10 18 true 65439 :=
  at173p9l10batch2Ok.1

end CollatzLocal.Narrow.TwinClaim
end
