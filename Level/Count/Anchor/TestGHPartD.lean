module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixE

/-! # The unmarked estimate at binary skip 189 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at189p2l10batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0f87⟩,
   ⟨17, false, 65432, [], 0x0f89⟩,
   ⟨17, false, 65428, [], 0x0f8d188100001781000016810000158100001481000013810000⟩,
   ⟨17, false, 65426, [], 0x0f8b1481000013810000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p2l10batch0Ok : proved 189 823 2 10 at189p2l10batch0 := by
  apply History.verify_sound (p := prefix2p10u189) prefix2p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at189p2l10a18r65424 : Cell 189 823 2 10 18 false 65424 :=
  at189p2l10batch0Ok.1

theorem at189p2l10a18r65432 : Cell 189 823 2 10 18 false 65432 :=
  at189p2l10batch0Ok.2.1

theorem at189p2l10a18r65428 : Cell 189 823 2 10 18 false 65428 :=
  at189p2l10batch0Ok.2.2.1

theorem at189p2l10a18r65426 : Cell 189 823 2 10 18 false 65426 :=
  at189p2l10batch0Ok.2.2.2.1

private def at189p2l10batch1 : List Branch :=
  [⟨17, false, 65430, [], 0x0d8e1b8100001a81000019810000188100001781000016810000158100001481000013810000⟩,
   ⟨17, false, 65425, [], 0x0f89⟩,
   ⟨17, false, 65433, [], 0x0d89⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p2l10batch1Ok : proved 189 823 2 10 at189p2l10batch1 := by
  apply History.verify_sound (p := prefix2p10u189) prefix2p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at189p2l10a18r65430 : Cell 189 823 2 10 18 false 65430 :=
  at189p2l10batch1Ok.1

theorem at189p2l10a18r65425 : Cell 189 823 2 10 18 false 65425 :=
  at189p2l10batch1Ok.2.1

theorem at189p2l10a18r65433 : Cell 189 823 2 10 18 false 65433 :=
  at189p2l10batch1Ok.2.2.1

private def at189p2l10batch2 : List Branch :=
  [⟨17, false, 65429, [], 0x0f8d188100001781000016810000158100001481000013810000⟩,
   ⟨17, false, 65427, [], 0x0f8c1781000016810000158100001481000013810000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p2l10batch2Ok : proved 189 823 2 10 at189p2l10batch2 := by
  apply History.verify_sound (p := prefix2p10u189) prefix2p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at189p2l10a18r65429 : Cell 189 823 2 10 18 false 65429 :=
  at189p2l10batch2Ok.1

theorem at189p2l10a18r65427 : Cell 189 823 2 10 18 false 65427 :=
  at189p2l10batch2Ok.2.1

private def at189p2l10batch3 : List Branch :=
  [⟨17, false, 65431, [], 0x0d8d188100001781000016810000158100001481000013810000⟩,
   ⟨17, true, 65432, [], 0x0e8b158100001481000013810000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p2l10batch3Ok : proved 189 823 2 10 at189p2l10batch3 := by
  apply History.verify_sound (p := prefix2p10u189) prefix2p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at189p2l10a18r65431 : Cell 189 823 2 10 18 false 65431 :=
  at189p2l10batch3Ok.1

theorem at189p2l10m18r65432 : Cell 189 823 2 10 18 true 65432 :=
  at189p2l10batch3Ok.2.1

private def at189p2l10batch4 : List Branch :=
  [⟨17, true, 65428, [], 0x0f8e19810000188100001781000016810000158100001481000013810000⟩,
   ⟨17, true, 65426, [], 0x118b158100001481000013810000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p2l10batch4Ok : proved 189 823 2 10 at189p2l10batch4 := by
  apply History.verify_sound (p := prefix2p10u189) prefix2p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at189p2l10m18r65428 : Cell 189 823 2 10 18 true 65428 :=
  at189p2l10batch4Ok.1

theorem at189p2l10m18r65426 : Cell 189 823 2 10 18 true 65426 :=
  at189p2l10batch4Ok.2.1

private def at189p2l10batch5 : List Branch :=
  [⟨17, true, 65430, [], 0x0e8e1a81000019810000188100001781000016810000158100001481000013810000⟩,
   ⟨17, true, 65425, [], 0x1189⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p2l10batch5Ok : proved 189 823 2 10 at189p2l10batch5 := by
  apply History.verify_sound (p := prefix2p10u189) prefix2p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at189p2l10m18r65430 : Cell 189 823 2 10 18 true 65430 :=
  at189p2l10batch5Ok.1

theorem at189p2l10m18r65425 : Cell 189 823 2 10 18 true 65425 :=
  at189p2l10batch5Ok.2.1

private def at189p2l10batch6 : List Branch :=
  [⟨17, true, 65429, [], 0x0d901d8d00000e8f00001b8100001a81000019810000188100001781000016810000158100001481000013810000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p2l10batch6Ok : proved 189 823 2 10 at189p2l10batch6 := by
  apply History.verify_sound (p := prefix2p10u189) prefix2p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at189p2l10m18r65429 : Cell 189 823 2 10 18 true 65429 :=
  at189p2l10batch6Ok.1

private def at189p2l10batch7 : List Branch :=
  [⟨17, true, 65427, [], 0x0e8e1a8c00000f8d0000188100001781000016810000158100001481000013810000⟩,
   ⟨17, true, 65431, [], 0x0f8c1781000016810000158100001481000013810000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p2l10batch7Ok : proved 189 823 2 10 at189p2l10batch7 := by
  apply History.verify_sound (p := prefix2p10u189) prefix2p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at189p2l10m18r65427 : Cell 189 823 2 10 18 true 65427 :=
  at189p2l10batch7Ok.1

theorem at189p2l10m18r65431 : Cell 189 823 2 10 18 true 65431 :=
  at189p2l10batch7Ok.2.1

end CollatzLocal.Narrow.TwinClaim
end
