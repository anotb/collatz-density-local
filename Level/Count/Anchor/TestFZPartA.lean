module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixDE

/-! # The unmarked estimate at binary skip 181 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at181p0l10batch0 : List Branch :=
  [⟨17, false, 65448, [], 0x0c84⟩,
   ⟨17, false, 65432, [], 0x0f8919880000188700001787000016860000158500001483000013850000⟩,
   ⟨17, false, 65428, [], 0x0f83⟩,
   ⟨17, false, 65436, [], 0x0e87167d0000157d0000147d0000137d0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p0l10batch0Ok : proved 181 823 0 10 at181p0l10batch0 := by
  apply History.verify_sound (p := prefix0p10u181) prefix0p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at181p0l10a18r65448 : Cell 181 823 0 10 18 false 65448 :=
  at181p0l10batch0Ok.1

theorem at181p0l10a18r65432 : Cell 181 823 0 10 18 false 65432 :=
  at181p0l10batch0Ok.2.1

theorem at181p0l10a18r65428 : Cell 181 823 0 10 18 false 65428 :=
  at181p0l10batch0Ok.2.2.1

theorem at181p0l10a18r65436 : Cell 181 823 0 10 18 false 65436 :=
  at181p0l10batch0Ok.2.2.2.1

private def at181p0l10batch1 : List Branch :=
  [⟨17, false, 65434, [], 0x0d8a1b8800000e8900000e890000187d0000177d0000167d0000157d0000147d0000137d0000⟩,
   ⟨17, false, 65430, [], 0x0f871786000016860000158500001485000013840000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p0l10batch1Ok : proved 181 823 0 10 at181p0l10batch1 := by
  apply History.verify_sound (p := prefix0p10u181) prefix0p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at181p0l10a18r65434 : Cell 181 823 0 10 18 false 65434 :=
  at181p0l10batch1Ok.1

theorem at181p0l10a18r65430 : Cell 181 823 0 10 18 false 65430 :=
  at181p0l10batch1Ok.2.1

private def at181p0l10batch2 : List Branch :=
  [⟨17, false, 65433, [], 0x0f8919880000188600001787000016860000157d0000147d0000137d0000⟩,
   ⟨17, false, 65429, [], 0x0f85148400000f850000⟩,
   ⟨17, false, 65437, [], 0x0e84⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p0l10batch2Ok : proved 181 823 0 10 at181p0l10batch2 := by
  apply History.verify_sound (p := prefix0p10u181) prefix0p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at181p0l10a18r65433 : Cell 181 823 0 10 18 false 65433 :=
  at181p0l10batch2Ok.1

theorem at181p0l10a18r65429 : Cell 181 823 0 10 18 false 65429 :=
  at181p0l10batch2Ok.2.1

theorem at181p0l10a18r65437 : Cell 181 823 0 10 18 false 65437 :=
  at181p0l10batch2Ok.2.2.1

private def at181p0l10batch3 : List Branch :=
  [⟨17, false, 65435, [], 0x0e88187d0000177d0000167d0000157d0000147d0000137d0000⟩,
   ⟨17, false, 65447, [], 0x107f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p0l10batch3Ok : proved 181 823 0 10 at181p0l10batch3 := by
  apply History.verify_sound (p := prefix0p10u181) prefix0p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at181p0l10a18r65435 : Cell 181 823 0 10 18 false 65435 :=
  at181p0l10batch3Ok.1

theorem at181p0l10a18r65447 : Cell 181 823 0 10 18 false 65447 :=
  at181p0l10batch3Ok.2.1

private def at181p0l10batch4 : List Branch :=
  [⟨17, false, 65431, [], 0x0e8a1b8700000e8900000e890000108800001787000016850000158600001484000013830000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p0l10batch4Ok : proved 181 823 0 10 at181p0l10batch4 := by
  apply History.verify_sound (p := prefix0p10u181) prefix0p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at181p0l10a18r65431 : Cell 181 823 0 10 18 false 65431 :=
  at181p0l10batch4Ok.1

private def at181p0l10batch5 : List Branch :=
  [⟨17, true, 65432, [], 0x0e8a1b8900001a88000019870000188800001785000016870000158600001485000013840000⟩,
   ⟨17, true, 65428, [], 0x0f84⟩,
   ⟨17, true, 65436, [], 0x0e86157d0000147d0000137d0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p0l10batch5Ok : proved 181 823 0 10 at181p0l10batch5 := by
  apply History.verify_sound (p := prefix0p10u181) prefix0p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at181p0l10m18r65432 : Cell 181 823 0 10 18 true 65432 :=
  at181p0l10batch5Ok.1

theorem at181p0l10m18r65428 : Cell 181 823 0 10 18 true 65428 :=
  at181p0l10batch5Ok.2.1

theorem at181p0l10m18r65436 : Cell 181 823 0 10 18 true 65436 :=
  at181p0l10batch5Ok.2.2.1

private def at181p0l10batch6 : List Branch :=
  [⟨17, true, 65434, [], 0x0f891a8600001988000018880000177d0000167d0000157d0000147d0000137d0000⟩,
   ⟨17, true, 65430, [], 0x0e89198400000e8800001087000010870000158600001486000013850000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p0l10batch6Ok : proved 181 823 0 10 at181p0l10batch6 := by
  apply History.verify_sound (p := prefix0p10u181) prefix0p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at181p0l10m18r65434 : Cell 181 823 0 10 18 true 65434 :=
  at181p0l10batch6Ok.1

theorem at181p0l10m18r65430 : Cell 181 823 0 10 18 true 65430 :=
  at181p0l10batch6Ok.2.1

private def at181p0l10batch7 : List Branch :=
  [⟨17, true, 65433, [], 0x0d8b1d8900000e8a00000e8a00001a87000019880000188800001784000016870000158600001485000013850000⟩,
   ⟨17, true, 65429, [], 0x108513830000⟩,
   ⟨17, true, 65437, [], 0x0e84⟩,
   ⟨17, true, 65427, [], 0x0e8513810000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p0l10batch7Ok : proved 181 823 0 10 at181p0l10batch7 := by
  apply History.verify_sound (p := prefix0p10u181) prefix0p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at181p0l10m18r65433 : Cell 181 823 0 10 18 true 65433 :=
  at181p0l10batch7Ok.1

theorem at181p0l10m18r65429 : Cell 181 823 0 10 18 true 65429 :=
  at181p0l10batch7Ok.2.1

theorem at181p0l10m18r65437 : Cell 181 823 0 10 18 true 65437 :=
  at181p0l10batch7Ok.2.2.1

theorem at181p0l10m18r65427 : Cell 181 823 0 10 18 true 65427 :=
  at181p0l10batch7Ok.2.2.2.1

private def at181p0l10batch8 : List Branch :=
  [⟨17, true, 65435, [], 0x0e88197d0000187d0000177d0000167d0000157d0000147d0000137d0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p0l10batch8Ok : proved 181 823 0 10 at181p0l10batch8 := by
  apply History.verify_sound (p := prefix0p10u181) prefix0p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at181p0l10m18r65435 : Cell 181 823 0 10 18 true 65435 :=
  at181p0l10batch8Ok.1

private def at181p0l10batch9 : List Branch :=
  [⟨17, true, 65431, [], 0x0e891a88000019880000188700001786000016860000158500001486000013840000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p0l10batch9Ok : proved 181 823 0 10 at181p0l10batch9 := by
  apply History.verify_sound (p := prefix0p10u181) prefix0p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at181p0l10m18r65431 : Cell 181 823 0 10 18 true 65431 :=
  at181p0l10batch9Ok.1

end CollatzLocal.Narrow.TwinClaim
end
