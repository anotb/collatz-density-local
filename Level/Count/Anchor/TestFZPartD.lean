module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixE

/-! # The unmarked estimate at binary skip 181 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at181p2l10batch0 : List Branch :=
  [⟨17, false, 65432, [], 0x0f86167c0000157c0000147c0000137c0000⟩,
   ⟨17, false, 65436, [], 0x0e84137c0000⟩,
   ⟨17, false, 65434, [], 0x0d88187c0000177c0000167c0000157c0000147c0000137c0000⟩,
   ⟨17, false, 65430, [], 0x0e84⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p2l10batch0Ok : proved 181 823 2 10 at181p2l10batch0 := by
  apply History.verify_sound (p := prefix2p10u181) prefix2p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at181p2l10a18r65432 : Cell 181 823 2 10 18 false 65432 :=
  at181p2l10batch0Ok.1

theorem at181p2l10a18r65436 : Cell 181 823 2 10 18 false 65436 :=
  at181p2l10batch0Ok.2.1

theorem at181p2l10a18r65434 : Cell 181 823 2 10 18 false 65434 :=
  at181p2l10batch0Ok.2.2.1

theorem at181p2l10a18r65430 : Cell 181 823 2 10 18 false 65430 :=
  at181p2l10batch0Ok.2.2.2.1

private def at181p2l10batch1 : List Branch :=
  [⟨17, false, 65433, [], 0x0e87177c0000167c0000157c0000147c0000137c0000⟩,
   ⟨17, false, 65429, [], 0x0f82⟩,
   ⟨17, false, 65435, [], 0x0e85137c0000⟩,
   ⟨17, false, 65431, [], 0x0f85137c0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p2l10batch1Ok : proved 181 823 2 10 at181p2l10batch1 := by
  apply History.verify_sound (p := prefix2p10u181) prefix2p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at181p2l10a18r65433 : Cell 181 823 2 10 18 false 65433 :=
  at181p2l10batch1Ok.1

theorem at181p2l10a18r65429 : Cell 181 823 2 10 18 false 65429 :=
  at181p2l10batch1Ok.2.1

theorem at181p2l10a18r65435 : Cell 181 823 2 10 18 false 65435 :=
  at181p2l10batch1Ok.2.2.1

theorem at181p2l10a18r65431 : Cell 181 823 2 10 18 false 65431 :=
  at181p2l10batch1Ok.2.2.2.1

private def at181p2l10batch2 : List Branch :=
  [⟨17, true, 65432, [], 0x0e8716850000157c0000147c0000137c0000⟩,
   ⟨17, true, 65436, [], 0x1183⟩,
   ⟨17, true, 65434, [], 0x0e87177c0000167c0000157c0000147c0000137c0000⟩,
   ⟨17, true, 65430, [], 0x0f84⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p2l10batch2Ok : proved 181 823 2 10 at181p2l10batch2 := by
  apply History.verify_sound (p := prefix2p10u181) prefix2p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at181p2l10m18r65432 : Cell 181 823 2 10 18 true 65432 :=
  at181p2l10batch2Ok.1

theorem at181p2l10m18r65436 : Cell 181 823 2 10 18 true 65436 :=
  at181p2l10batch2Ok.2.1

theorem at181p2l10m18r65434 : Cell 181 823 2 10 18 true 65434 :=
  at181p2l10batch2Ok.2.2.1

theorem at181p2l10m18r65430 : Cell 181 823 2 10 18 true 65430 :=
  at181p2l10batch2Ok.2.2.2.1

private def at181p2l10batch3 : List Branch :=
  [⟨17, true, 65433, [], 0x0e88198600000e880000177c0000167c0000157c0000147c0000137c0000⟩,
   ⟨17, true, 65429, [], 0x0e84⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p2l10batch3Ok : proved 181 823 2 10 at181p2l10batch3 := by
  apply History.verify_sound (p := prefix2p10u181) prefix2p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at181p2l10m18r65433 : Cell 181 823 2 10 18 true 65433 :=
  at181p2l10batch3Ok.1

theorem at181p2l10m18r65429 : Cell 181 823 2 10 18 true 65429 :=
  at181p2l10batch3Ok.2.1

private def at181p2l10batch4 : List Branch :=
  [⟨17, true, 65435, [], 0x0d891a7c0000197c0000187c0000177c0000167c0000157c0000147c0000137c0000⟩,
   ⟨17, true, 65431, [], 0x0f861585000014850000137c0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p2l10batch4Ok : proved 181 823 2 10 at181p2l10batch4 := by
  apply History.verify_sound (p := prefix2p10u181) prefix2p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at181p2l10m18r65435 : Cell 181 823 2 10 18 true 65435 :=
  at181p2l10batch4Ok.1

theorem at181p2l10m18r65431 : Cell 181 823 2 10 18 true 65431 :=
  at181p2l10batch4Ok.2.1

end CollatzLocal.Narrow.TwinClaim
end
