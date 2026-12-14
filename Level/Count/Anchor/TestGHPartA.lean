module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixDE

/-! # The unmarked estimate at binary skip 189 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at189p0l10batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0f8b1482000013820000⟩,
   ⟨17, false, 65432, [], 0x108b1482000013820000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p0l10batch0Ok : proved 189 823 0 10 at189p0l10batch0 := by
  apply History.verify_sound (p := prefix0p10u189) prefix0p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at189p0l10a18r65424 : Cell 189 823 0 10 18 false 65424 :=
  at189p0l10batch0Ok.1

theorem at189p0l10a18r65432 : Cell 189 823 0 10 18 false 65432 :=
  at189p0l10batch0Ok.2.1

private def at189p0l10batch1 : List Branch :=
  [⟨17, false, 65428, [], 0x0e911e8f00000e9000000e9000001b8e00001a82000019820000188200001782000016820000158200001482000013820000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p0l10batch1Ok : proved 189 823 0 10 at189p0l10batch1 := by
  apply History.verify_sound (p := prefix0p10u189) prefix0p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at189p0l10a18r65428 : Cell 189 823 0 10 18 false 65428 :=
  at189p0l10batch1Ok.1

private def at189p0l10batch2 : List Branch :=
  [⟨17, false, 65426, [], 0x0e8f1b8c00000f8e00000f8e0000188d00001782000016820000158200001482000013820000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p0l10batch2Ok : proved 189 823 0 10 at189p0l10batch2 := by
  apply History.verify_sound (p := prefix0p10u189) prefix0p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at189p0l10a18r65426 : Cell 189 823 0 10 18 false 65426 :=
  at189p0l10batch2Ok.1

private def at189p0l10batch3 : List Branch :=
  [⟨17, false, 65430, [], 0x0f8f1b8200001a82000019820000188200001782000016820000158200001482000013820000⟩,
   ⟨17, false, 65425, [], 0x108c16820000158200001482000013820000⟩,
   ⟨17, false, 65433, [], 0x1088⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p0l10batch3Ok : proved 189 823 0 10 at189p0l10batch3 := by
  apply History.verify_sound (p := prefix0p10u189) prefix0p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at189p0l10a18r65430 : Cell 189 823 0 10 18 false 65430 :=
  at189p0l10batch3Ok.1

theorem at189p0l10a18r65425 : Cell 189 823 0 10 18 false 65425 :=
  at189p0l10batch3Ok.2.1

theorem at189p0l10a18r65433 : Cell 189 823 0 10 18 false 65433 :=
  at189p0l10batch3Ok.2.2.1

private def at189p0l10batch4 : List Branch :=
  [⟨17, false, 65429, [], 0x0e901d8f00001c8200001b8200001a82000019820000188200001782000016820000158200001482000013820000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p0l10batch4Ok : proved 189 823 0 10 at189p0l10batch4 := by
  apply History.verify_sound (p := prefix0p10u189) prefix0p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at189p0l10a18r65429 : Cell 189 823 0 10 18 false 65429 :=
  at189p0l10batch4Ok.1

private def at189p0l10batch5 : List Branch :=
  [⟨17, false, 65427, [], 0x0e901c8e00000f8f00001a8e0000198d0000188200001782000016820000158200001482000013820000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p0l10batch5Ok : proved 189 823 0 10 at189p0l10batch5 := by
  apply History.verify_sound (p := prefix0p10u189) prefix0p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at189p0l10a18r65427 : Cell 189 823 0 10 18 false 65427 :=
  at189p0l10batch5Ok.1

private def at189p0l10batch6 : List Branch :=
  [⟨17, false, 65431, [], 0x0e8f1b8200001a82000019820000188200001782000016820000158200001482000013820000⟩,
   ⟨17, false, 65423, [], 0x0f88⟩,
   ⟨17, true, 65424, [], 0x118a13820000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p0l10batch6Ok : proved 189 823 0 10 at189p0l10batch6 := by
  apply History.verify_sound (p := prefix0p10u189) prefix0p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at189p0l10a18r65431 : Cell 189 823 0 10 18 false 65431 :=
  at189p0l10batch6Ok.1

theorem at189p0l10a18r65423 : Cell 189 823 0 10 18 false 65423 :=
  at189p0l10batch6Ok.2.1

theorem at189p0l10m18r65424 : Cell 189 823 0 10 18 true 65424 :=
  at189p0l10batch6Ok.2.2.1

private def at189p0l10batch7 : List Branch :=
  [⟨17, true, 65432, [], 0x0f8c16820000158200001482000013820000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p0l10batch7Ok : proved 189 823 0 10 at189p0l10batch7 := by
  apply History.verify_sound (p := prefix0p10u189) prefix0p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at189p0l10m18r65432 : Cell 189 823 0 10 18 true 65432 :=
  at189p0l10batch7Ok.1

private def at189p0l10batch8 : List Branch :=
  [⟨17, true, 65428, [], 0x0f901d8e00001c8f00001b8f00001a82000019820000188200001782000016820000158200001482000013820000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p0l10batch8Ok : proved 189 823 0 10 at189p0l10batch8 := by
  apply History.verify_sound (p := prefix0p10u189) prefix0p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at189p0l10m18r65428 : Cell 189 823 0 10 18 true 65428 :=
  at189p0l10batch8Ok.1

private def at189p0l10batch9 : List Branch :=
  [⟨17, true, 65426, [], 0x108e1a8d0000198d0000188c00001782000016820000158200001482000013820000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p0l10batch9Ok : proved 189 823 0 10 at189p0l10batch9 := by
  apply History.verify_sound (p := prefix0p10u189) prefix0p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at189p0l10m18r65426 : Cell 189 823 0 10 18 true 65426 :=
  at189p0l10batch9Ok.1

private def at189p0l10batch10 : List Branch :=
  [⟨17, true, 65430, [], 0x0d911e8200001d8200001c8200001b8200001a82000019820000188200001782000016820000158200001482000013820000⟩,
   ⟨17, true, 65422, [], 0x0e8a13820000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p0l10batch10Ok : proved 189 823 0 10 at189p0l10batch10 := by
  apply History.verify_sound (p := prefix0p10u189) prefix0p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at189p0l10m18r65430 : Cell 189 823 0 10 18 true 65430 :=
  at189p0l10batch10Ok.1

theorem at189p0l10m18r65422 : Cell 189 823 0 10 18 true 65422 :=
  at189p0l10batch10Ok.2.1

private def at189p0l10batch11 : List Branch :=
  [⟨17, true, 65425, [], 0x0e8e198900000f8d0000178c000016820000158200001482000013820000⟩,
   ⟨17, true, 65433, [], 0x0f89⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p0l10batch11Ok : proved 189 823 0 10 at189p0l10batch11 := by
  apply History.verify_sound (p := prefix0p10u189) prefix0p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at189p0l10m18r65425 : Cell 189 823 0 10 18 true 65425 :=
  at189p0l10batch11Ok.1

theorem at189p0l10m18r65433 : Cell 189 823 0 10 18 true 65433 :=
  at189p0l10batch11Ok.2.1

private def at189p0l10batch12 : List Branch :=
  [⟨17, true, 65429, [], 0x0092208f00000e9100000f9000000f9000001c8e00001b8200001a82000019820000188200001782000016820000158200001482000013820000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p0l10batch12Ok : proved 189 823 0 10 at189p0l10batch12 := by
  apply History.verify_sound (p := prefix0p10u189) prefix0p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at189p0l10m18r65429 : Cell 189 823 0 10 18 true 65429 :=
  at189p0l10batch12Ok.1

private def at189p0l10batch13 : List Branch :=
  [⟨17, true, 65427, [], 0x0e901d8f00001c8f00001b8e00001a8d0000198c0000188200001782000016820000158200001482000013820000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p0l10batch13Ok : proved 189 823 0 10 at189p0l10batch13 := by
  apply History.verify_sound (p := prefix0p10u189) prefix0p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at189p0l10m18r65427 : Cell 189 823 0 10 18 true 65427 :=
  at189p0l10batch13Ok.1

private def at189p0l10batch14 : List Branch :=
  [⟨17, true, 65431, [], 0x0f8e19820000188200001782000016820000158200001482000013820000⟩,
   ⟨17, true, 65423, [], 0x0f89⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p0l10batch14Ok : proved 189 823 0 10 at189p0l10batch14 := by
  apply History.verify_sound (p := prefix0p10u189) prefix0p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at189p0l10m18r65431 : Cell 189 823 0 10 18 true 65431 :=
  at189p0l10batch14Ok.1

theorem at189p0l10m18r65423 : Cell 189 823 0 10 18 true 65423 :=
  at189p0l10batch14Ok.2.1

end CollatzLocal.Narrow.TwinClaim
end
