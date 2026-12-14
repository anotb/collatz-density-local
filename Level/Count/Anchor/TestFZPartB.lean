module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixB

/-! # The unmarked estimate at binary skip 181 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at181p1l10batch0 : List Branch :=
  [⟨17, false, 65448, [], 0x107d⟩,
   ⟨17, false, 65432, [], 0x0d8a1b8600000d8900000e880000187d0000177d0000167d0000157d0000147d0000137d0000⟩,
   ⟨17, false, 65428, [], 0x0e84⟩,
   ⟨17, false, 65436, [], 0x0e84⟩,
   ⟨17, false, 65434, [], 0x0e87167d0000157d0000147d0000137d0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p1l10batch0Ok : proved 181 823 1 10 at181p1l10batch0 := by
  apply History.verify_sound (p := prefix1p10u181) prefix1p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at181p1l10a18r65448 : Cell 181 823 1 10 18 false 65448 :=
  at181p1l10batch0Ok.1

theorem at181p1l10a18r65432 : Cell 181 823 1 10 18 false 65432 :=
  at181p1l10batch0Ok.2.1

theorem at181p1l10a18r65428 : Cell 181 823 1 10 18 false 65428 :=
  at181p1l10batch0Ok.2.2.1

theorem at181p1l10a18r65436 : Cell 181 823 1 10 18 false 65436 :=
  at181p1l10batch0Ok.2.2.2.1

theorem at181p1l10a18r65434 : Cell 181 823 1 10 18 false 65434 :=
  at181p1l10batch0Ok.2.2.2.2.1

private def at181p1l10batch1 : List Branch :=
  [⟨17, false, 65430, [], 0x0e85147d0000137d0000⟩,
   ⟨17, false, 65433, [], 0x0f87167d0000157d0000147d0000137d0000⟩,
   ⟨17, false, 65429, [], 0x0e84⟩,
   ⟨17, false, 65437, [], 0x0e82⟩,
   ⟨17, false, 65435, [], 0x0e86157d0000147d0000137d0000⟩,
   ⟨17, false, 65447, [], 0x117d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p1l10batch1Ok : proved 181 823 1 10 at181p1l10batch1 := by
  apply History.verify_sound (p := prefix1p10u181) prefix1p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at181p1l10a18r65430 : Cell 181 823 1 10 18 false 65430 :=
  at181p1l10batch1Ok.1

theorem at181p1l10a18r65433 : Cell 181 823 1 10 18 false 65433 :=
  at181p1l10batch1Ok.2.1

theorem at181p1l10a18r65429 : Cell 181 823 1 10 18 false 65429 :=
  at181p1l10batch1Ok.2.2.1

theorem at181p1l10a18r65437 : Cell 181 823 1 10 18 false 65437 :=
  at181p1l10batch1Ok.2.2.2.1

theorem at181p1l10a18r65435 : Cell 181 823 1 10 18 false 65435 :=
  at181p1l10batch1Ok.2.2.2.2.1

theorem at181p1l10a18r65447 : Cell 181 823 1 10 18 false 65447 :=
  at181p1l10batch1Ok.2.2.2.2.2.1

private def at181p1l10batch2 : List Branch :=
  [⟨17, false, 65431, [], 0x0f86157d0000147d0000137d0000⟩,
   ⟨17, true, 65432, [], 0x0e8818860000177d0000167d0000157d0000147d0000137d0000⟩,
   ⟨17, true, 65428, [], 0x0e84137d0000⟩,
   ⟨17, true, 65436, [], 0x0f84⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p1l10batch2Ok : proved 181 823 1 10 at181p1l10batch2 := by
  apply History.verify_sound (p := prefix1p10u181) prefix1p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at181p1l10a18r65431 : Cell 181 823 1 10 18 false 65431 :=
  at181p1l10batch2Ok.1

theorem at181p1l10m18r65432 : Cell 181 823 1 10 18 true 65432 :=
  at181p1l10batch2Ok.2.1

theorem at181p1l10m18r65428 : Cell 181 823 1 10 18 true 65428 :=
  at181p1l10batch2Ok.2.2.1

theorem at181p1l10m18r65436 : Cell 181 823 1 10 18 true 65436 :=
  at181p1l10batch2Ok.2.2.2.1

private def at181p1l10batch3 : List Branch :=
  [⟨17, true, 65434, [], 0x0e88187d0000177d0000167d0000157d0000147d0000137d0000⟩,
   ⟨17, true, 65430, [], 0x0f85137d0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p1l10batch3Ok : proved 181 823 1 10 at181p1l10batch3 := by
  apply History.verify_sound (p := prefix1p10u181) prefix1p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at181p1l10m18r65434 : Cell 181 823 1 10 18 true 65434 :=
  at181p1l10batch3Ok.1

theorem at181p1l10m18r65430 : Cell 181 823 1 10 18 true 65430 :=
  at181p1l10batch3Ok.2.1

private def at181p1l10batch4 : List Branch :=
  [⟨17, true, 65433, [], 0x0e88187d0000177d0000167d0000157d0000147d0000137d0000⟩,
   ⟨17, true, 65429, [], 0x0e84⟩,
   ⟨17, true, 65437, [], 0x0e83⟩,
   ⟨17, true, 65427, [], 0x0d84⟩,
   ⟨17, true, 65435, [], 0x0f86157d0000147d0000137d0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p1l10batch4Ok : proved 181 823 1 10 at181p1l10batch4 := by
  apply History.verify_sound (p := prefix1p10u181) prefix1p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at181p1l10m18r65433 : Cell 181 823 1 10 18 true 65433 :=
  at181p1l10batch4Ok.1

theorem at181p1l10m18r65429 : Cell 181 823 1 10 18 true 65429 :=
  at181p1l10batch4Ok.2.1

theorem at181p1l10m18r65437 : Cell 181 823 1 10 18 true 65437 :=
  at181p1l10batch4Ok.2.2.1

theorem at181p1l10m18r65427 : Cell 181 823 1 10 18 true 65427 :=
  at181p1l10batch4Ok.2.2.2.1

theorem at181p1l10m18r65435 : Cell 181 823 1 10 18 true 65435 :=
  at181p1l10batch4Ok.2.2.2.2.1

private def at181p1l10batch5 : List Branch :=
  [⟨17, true, 65431, [], 0x0d89198300000e8800000e870000167d0000157d0000147d0000137d0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p1l10batch5Ok : proved 181 823 1 10 at181p1l10batch5 := by
  apply History.verify_sound (p := prefix1p10u181) prefix1p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at181p1l10m18r65431 : Cell 181 823 1 10 18 true 65431 :=
  at181p1l10batch5Ok.1

end CollatzLocal.Narrow.TwinClaim
end
