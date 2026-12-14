module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixB

/-! # The unmarked estimate at binary skip 189 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at189p1l10batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0e89⟩,
   ⟨17, false, 65432, [], 0x0d8c16820000158200001482000013820000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p1l10batch0Ok : proved 189 823 1 10 at189p1l10batch0 := by
  apply History.verify_sound (p := prefix1p10u189) prefix1p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at189p1l10a18r65424 : Cell 189 823 1 10 18 false 65424 :=
  at189p1l10batch0Ok.1

theorem at189p1l10a18r65432 : Cell 189 823 1 10 18 false 65432 :=
  at189p1l10batch0Ok.2.1

private def at189p1l10batch1 : List Branch :=
  [⟨17, false, 65428, [], 0x0e8f1c8200001b8200001a82000019820000188200001782000016820000158200001482000013820000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p1l10batch1Ok : proved 189 823 1 10 at189p1l10batch1 := by
  apply History.verify_sound (p := prefix1p10u189) prefix1p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at189p1l10a18r65428 : Cell 189 823 1 10 18 false 65428 :=
  at189p1l10batch1Ok.1

private def at189p1l10batch2 : List Branch :=
  [⟨17, false, 65426, [], 0x0e8d188200001782000016820000158200001482000013820000⟩,
   ⟨17, false, 65430, [], 0x0e8e19820000188200001782000016820000158200001482000013820000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p1l10batch2Ok : proved 189 823 1 10 at189p1l10batch2 := by
  apply History.verify_sound (p := prefix1p10u189) prefix1p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at189p1l10a18r65426 : Cell 189 823 1 10 18 false 65426 :=
  at189p1l10batch2Ok.1

theorem at189p1l10a18r65430 : Cell 189 823 1 10 18 false 65430 :=
  at189p1l10batch2Ok.2.1

private def at189p1l10batch3 : List Branch :=
  [⟨17, false, 65425, [], 0x0f8a1482000013820000⟩,
   ⟨17, false, 65433, [], 0x0e89⟩,
   ⟨17, false, 65429, [], 0x0f8e19820000188200001782000016820000158200001482000013820000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p1l10batch3Ok : proved 189 823 1 10 at189p1l10batch3 := by
  apply History.verify_sound (p := prefix1p10u189) prefix1p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at189p1l10a18r65425 : Cell 189 823 1 10 18 false 65425 :=
  at189p1l10batch3Ok.1

theorem at189p1l10a18r65433 : Cell 189 823 1 10 18 false 65433 :=
  at189p1l10batch3Ok.2.1

theorem at189p1l10a18r65429 : Cell 189 823 1 10 18 false 65429 :=
  at189p1l10batch3Ok.2.2.1

private def at189p1l10batch4 : List Branch :=
  [⟨17, false, 65427, [], 0x0e8f1b8200001a82000019820000188200001782000016820000158200001482000013820000⟩,
   ⟨17, false, 65431, [], 0x0e8c1782000016820000158200001482000013820000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p1l10batch4Ok : proved 189 823 1 10 at189p1l10batch4 := by
  apply History.verify_sound (p := prefix1p10u189) prefix1p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at189p1l10a18r65427 : Cell 189 823 1 10 18 false 65427 :=
  at189p1l10batch4Ok.1

theorem at189p1l10a18r65431 : Cell 189 823 1 10 18 false 65431 :=
  at189p1l10batch4Ok.2.1

private def at189p1l10batch5 : List Branch :=
  [⟨17, false, 65423, [], 0x0e89⟩,
   ⟨17, true, 65424, [], 0x0f89⟩,
   ⟨17, true, 65432, [], 0x0f8a13820000⟩,
   ⟨17, true, 65428, [], 0x0e8f1b8200001a82000019820000188200001782000016820000158200001482000013820000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p1l10batch5Ok : proved 189 823 1 10 at189p1l10batch5 := by
  apply History.verify_sound (p := prefix1p10u189) prefix1p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at189p1l10a18r65423 : Cell 189 823 1 10 18 false 65423 :=
  at189p1l10batch5Ok.1

theorem at189p1l10m18r65424 : Cell 189 823 1 10 18 true 65424 :=
  at189p1l10batch5Ok.2.1

theorem at189p1l10m18r65432 : Cell 189 823 1 10 18 true 65432 :=
  at189p1l10batch5Ok.2.2.1

theorem at189p1l10m18r65428 : Cell 189 823 1 10 18 true 65428 :=
  at189p1l10batch5Ok.2.2.2.1

private def at189p1l10batch6 : List Branch :=
  [⟨17, true, 65426, [], 0x0e8e19820000188200001782000016820000158200001482000013820000⟩,
   ⟨17, true, 65430, [], 0x0f8e19820000188200001782000016820000158200001482000013820000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p1l10batch6Ok : proved 189 823 1 10 at189p1l10batch6 := by
  apply History.verify_sound (p := prefix1p10u189) prefix1p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at189p1l10m18r65426 : Cell 189 823 1 10 18 true 65426 :=
  at189p1l10batch6Ok.1

theorem at189p1l10m18r65430 : Cell 189 823 1 10 18 true 65430 :=
  at189p1l10batch6Ok.2.1

private def at189p1l10batch7 : List Branch :=
  [⟨17, true, 65422, [], 0x0d89⟩,
   ⟨17, true, 65425, [], 0x118a13820000⟩,
   ⟨17, true, 65433, [], 0x0e88⟩,
   ⟨17, true, 65429, [], 0x0e8f1b8200001a82000019820000188200001782000016820000158200001482000013820000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p1l10batch7Ok : proved 189 823 1 10 at189p1l10batch7 := by
  apply History.verify_sound (p := prefix1p10u189) prefix1p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at189p1l10m18r65422 : Cell 189 823 1 10 18 true 65422 :=
  at189p1l10batch7Ok.1

theorem at189p1l10m18r65425 : Cell 189 823 1 10 18 true 65425 :=
  at189p1l10batch7Ok.2.1

theorem at189p1l10m18r65433 : Cell 189 823 1 10 18 true 65433 :=
  at189p1l10batch7Ok.2.2.1

theorem at189p1l10m18r65429 : Cell 189 823 1 10 18 true 65429 :=
  at189p1l10batch7Ok.2.2.2.1

private def at189p1l10batch8 : List Branch :=
  [⟨17, true, 65427, [], 0x0d911e8d00000d9000000d9000001b8200001a82000019820000188200001782000016820000158200001482000013820000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p1l10batch8Ok : proved 189 823 1 10 at189p1l10batch8 := by
  apply History.verify_sound (p := prefix1p10u189) prefix1p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at189p1l10m18r65427 : Cell 189 823 1 10 18 true 65427 :=
  at189p1l10batch8Ok.1

private def at189p1l10batch9 : List Branch :=
  [⟨17, true, 65431, [], 0x0e8d188200001782000016820000158200001482000013820000⟩,
   ⟨17, true, 65423, [], 0x0e8913820000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p1l10batch9Ok : proved 189 823 1 10 at189p1l10batch9 := by
  apply History.verify_sound (p := prefix1p10u189) prefix1p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at189p1l10m18r65431 : Cell 189 823 1 10 18 true 65431 :=
  at189p1l10batch9Ok.1

theorem at189p1l10m18r65423 : Cell 189 823 1 10 18 true 65423 :=
  at189p1l10batch9Ok.2.1

end CollatzLocal.Narrow.TwinClaim
end
