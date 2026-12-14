module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixL

/-! # The unmarked estimate at binary skip 189 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at189p4l10batch0 : List Branch :=
  [⟨17, false, 65432, [], 0x0e89⟩,
   ⟨17, false, 65428, [], 0x0d8f1b8100001a81000019810000188100001781000016810000158100001481000013810000⟩,
   ⟨17, false, 65426, [], 0x0f89⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p4l10batch0Ok : proved 189 823 4 10 at189p4l10batch0 := by
  apply History.verify_sound (p := prefix4p10u189) prefix4p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at189p4l10a18r65432 : Cell 189 823 4 10 18 false 65432 :=
  at189p4l10batch0Ok.1

theorem at189p4l10a18r65428 : Cell 189 823 4 10 18 false 65428 :=
  at189p4l10batch0Ok.2.1

theorem at189p4l10a18r65426 : Cell 189 823 4 10 18 false 65426 :=
  at189p4l10batch0Ok.2.2.1

private def at189p4l10batch1 : List Branch :=
  [⟨17, false, 65430, [], 0x0d8d19810000188100001781000016810000158100001481000013810000⟩,
   ⟨17, false, 65425, [], 0x0e89⟩,
   ⟨17, false, 65433, [], 0x0d89⟩,
   ⟨17, false, 65429, [], 0x0f8c1781000016810000158100001481000013810000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p4l10batch1Ok : proved 189 823 4 10 at189p4l10batch1 := by
  apply History.verify_sound (p := prefix4p10u189) prefix4p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at189p4l10a18r65430 : Cell 189 823 4 10 18 false 65430 :=
  at189p4l10batch1Ok.1

theorem at189p4l10a18r65425 : Cell 189 823 4 10 18 false 65425 :=
  at189p4l10batch1Ok.2.1

theorem at189p4l10a18r65433 : Cell 189 823 4 10 18 false 65433 :=
  at189p4l10batch1Ok.2.2.1

theorem at189p4l10a18r65429 : Cell 189 823 4 10 18 false 65429 :=
  at189p4l10batch1Ok.2.2.2.1

private def at189p4l10batch2 : List Branch :=
  [⟨17, false, 65427, [], 0x0d8d188100001781000016810000158100001481000013810000⟩,
   ⟨17, false, 65431, [], 0x0e8b158100001481000013810000⟩,
   ⟨17, true, 65424, [], 0x0e89⟩,
   ⟨17, true, 65432, [], 0x0e8a1481000013810000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p4l10batch2Ok : proved 189 823 4 10 at189p4l10batch2 := by
  apply History.verify_sound (p := prefix4p10u189) prefix4p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at189p4l10a18r65427 : Cell 189 823 4 10 18 false 65427 :=
  at189p4l10batch2Ok.1

theorem at189p4l10a18r65431 : Cell 189 823 4 10 18 false 65431 :=
  at189p4l10batch2Ok.2.1

theorem at189p4l10m18r65424 : Cell 189 823 4 10 18 true 65424 :=
  at189p4l10batch2Ok.2.2.1

theorem at189p4l10m18r65432 : Cell 189 823 4 10 18 true 65432 :=
  at189p4l10batch2Ok.2.2.2.1

private def at189p4l10batch3 : List Branch :=
  [⟨17, true, 65428, [], 0x0c911e8c00000d9000000d9000000d8f00001a81000019810000188100001781000016810000158100001481000013810000⟩,
   ⟨17, true, 65426, [], 0x0f8a13810000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p4l10batch3Ok : proved 189 823 4 10 at189p4l10batch3 := by
  apply History.verify_sound (p := prefix4p10u189) prefix4p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at189p4l10m18r65428 : Cell 189 823 4 10 18 true 65428 :=
  at189p4l10batch3Ok.1

theorem at189p4l10m18r65426 : Cell 189 823 4 10 18 true 65426 :=
  at189p4l10batch3Ok.2.1

private def at189p4l10batch4 : List Branch :=
  [⟨17, true, 65430, [], 0x0e8e19810000188100001781000016810000158100001481000013810000⟩,
   ⟨17, true, 65425, [], 0x0f88⟩,
   ⟨17, true, 65433, [], 0x0e87⟩,
   ⟨17, true, 65429, [], 0x0f8d1781000016810000158100001481000013810000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p4l10batch4Ok : proved 189 823 4 10 at189p4l10batch4 := by
  apply History.verify_sound (p := prefix4p10u189) prefix4p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at189p4l10m18r65430 : Cell 189 823 4 10 18 true 65430 :=
  at189p4l10batch4Ok.1

theorem at189p4l10m18r65425 : Cell 189 823 4 10 18 true 65425 :=
  at189p4l10batch4Ok.2.1

theorem at189p4l10m18r65433 : Cell 189 823 4 10 18 true 65433 :=
  at189p4l10batch4Ok.2.2.1

theorem at189p4l10m18r65429 : Cell 189 823 4 10 18 true 65429 :=
  at189p4l10batch4Ok.2.2.2.1

private def at189p4l10batch5 : List Branch :=
  [⟨17, true, 65427, [], 0x0f8c16810000158100001481000013810000⟩,
   ⟨17, true, 65431, [], 0x0e8c16810000158100001481000013810000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p4l10batch5Ok : proved 189 823 4 10 at189p4l10batch5 := by
  apply History.verify_sound (p := prefix4p10u189) prefix4p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at189p4l10m18r65427 : Cell 189 823 4 10 18 true 65427 :=
  at189p4l10batch5Ok.1

theorem at189p4l10m18r65431 : Cell 189 823 4 10 18 true 65431 :=
  at189p4l10batch5Ok.2.1

end CollatzLocal.Narrow.TwinClaim
end
