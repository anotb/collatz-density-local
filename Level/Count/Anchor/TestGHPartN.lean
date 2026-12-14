module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBG
public import Level.Count.Angles.PrefixAR
public import Level.Count.Angles.PrefixBI

/-! # The unmarked estimate at binary skip 189 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at189p10l10batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0d87⟩,
   ⟨17, false, 65432, [], 0x0d89⟩,
   ⟨17, false, 65428, [], 0x0f89⟩,
   ⟨17, false, 65426, [], 0x0d89⟩,
   ⟨17, false, 65434, [], 0x0d85⟩,
   ⟨17, false, 65430, [], 0x0e8a13800000⟩,
   ⟨17, false, 65425, [], 0x0d89⟩,
   ⟨17, false, 65433, [], 0x0c89⟩,
   ⟨17, false, 65429, [], 0x0e8a1480000013800000⟩,
   ⟨17, false, 65427, [], 0x0e89⟩,
   ⟨17, false, 65431, [], 0x0e89⟩,
   ⟨17, true, 65424, [], 0x0d89⟩,
   ⟨17, true, 65432, [], 0x0e89⟩,
   ⟨17, true, 65428, [], 0x108a13800000⟩,
   ⟨17, true, 65426, [], 0x0e89⟩,
   ⟨17, true, 65434, [], 0x0c89⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p10l10batch0Ok : proved 189 823 10 10 at189p10l10batch0 := by
  apply History.verify_sound (p := prefix10p10u189) prefix10p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at189p10l10a18r65424 : Cell 189 823 10 10 18 false 65424 :=
  at189p10l10batch0Ok.1

theorem at189p10l10a18r65432 : Cell 189 823 10 10 18 false 65432 :=
  at189p10l10batch0Ok.2.1

theorem at189p10l10a18r65428 : Cell 189 823 10 10 18 false 65428 :=
  at189p10l10batch0Ok.2.2.1

theorem at189p10l10a18r65426 : Cell 189 823 10 10 18 false 65426 :=
  at189p10l10batch0Ok.2.2.2.1

theorem at189p10l10a18r65434 : Cell 189 823 10 10 18 false 65434 :=
  at189p10l10batch0Ok.2.2.2.2.1

theorem at189p10l10a18r65430 : Cell 189 823 10 10 18 false 65430 :=
  at189p10l10batch0Ok.2.2.2.2.2.1

theorem at189p10l10a18r65425 : Cell 189 823 10 10 18 false 65425 :=
  at189p10l10batch0Ok.2.2.2.2.2.2.1

theorem at189p10l10a18r65433 : Cell 189 823 10 10 18 false 65433 :=
  at189p10l10batch0Ok.2.2.2.2.2.2.2.1

theorem at189p10l10a18r65429 : Cell 189 823 10 10 18 false 65429 :=
  at189p10l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at189p10l10a18r65427 : Cell 189 823 10 10 18 false 65427 :=
  at189p10l10batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at189p10l10a18r65431 : Cell 189 823 10 10 18 false 65431 :=
  at189p10l10batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at189p10l10m18r65424 : Cell 189 823 10 10 18 true 65424 :=
  at189p10l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at189p10l10m18r65432 : Cell 189 823 10 10 18 true 65432 :=
  at189p10l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at189p10l10m18r65428 : Cell 189 823 10 10 18 true 65428 :=
  at189p10l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at189p10l10m18r65426 : Cell 189 823 10 10 18 true 65426 :=
  at189p10l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at189p10l10m18r65434 : Cell 189 823 10 10 18 true 65434 :=
  at189p10l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private def at189p10l10batch1 : List Branch :=
  [⟨17, true, 65430, [], 0x0e8b158000001480000013800000⟩,
   ⟨17, true, 65425, [], 0x0d89⟩,
   ⟨17, true, 65433, [], 0x0e88⟩,
   ⟨17, true, 65429, [], 0x0f8b158000001480000013800000⟩,
   ⟨17, true, 65427, [], 0x0e8b1480000013800000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p10l10batch1Ok : proved 189 823 10 10 at189p10l10batch1 := by
  apply History.verify_sound (p := prefix10p10u189) prefix10p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at189p10l10m18r65430 : Cell 189 823 10 10 18 true 65430 :=
  at189p10l10batch1Ok.1

theorem at189p10l10m18r65425 : Cell 189 823 10 10 18 true 65425 :=
  at189p10l10batch1Ok.2.1

theorem at189p10l10m18r65433 : Cell 189 823 10 10 18 true 65433 :=
  at189p10l10batch1Ok.2.2.1

theorem at189p10l10m18r65429 : Cell 189 823 10 10 18 true 65429 :=
  at189p10l10batch1Ok.2.2.2.1

theorem at189p10l10m18r65427 : Cell 189 823 10 10 18 true 65427 :=
  at189p10l10batch1Ok.2.2.2.2.1

private def at189p10l10batch2 : List Branch :=
  [⟨17, true, 65431, [], 0x0e8b158000001480000013800000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p10l10batch2Ok : proved 189 823 10 10 at189p10l10batch2 := by
  apply History.verify_sound (p := prefix10p10u189) prefix10p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at189p10l10m18r65431 : Cell 189 823 10 10 18 true 65431 :=
  at189p10l10batch2Ok.1

private def at189p11l10batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0c89⟩,
   ⟨17, false, 65432, [], 0x0d89⟩,
   ⟨17, false, 65428, [], 0x0e8a1480000013800000⟩,
   ⟨17, false, 65426, [], 0x0e87⟩,
   ⟨17, false, 65434, [], 0x0c89⟩,
   ⟨17, false, 65430, [], 0x0e8913800000⟩,
   ⟨17, false, 65425, [], 0x0d89⟩,
   ⟨17, false, 65433, [], 0x0d87⟩,
   ⟨17, false, 65429, [], 0x0e8a13800000⟩,
   ⟨17, false, 65427, [], 0x0d8a1480000013800000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p11l10batch0Ok : proved 189 823 11 10 at189p11l10batch0 := by
  apply History.verify_sound (p := prefix11p10u189) prefix11p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at189p11l10a18r65424 : Cell 189 823 11 10 18 false 65424 :=
  at189p11l10batch0Ok.1

theorem at189p11l10a18r65432 : Cell 189 823 11 10 18 false 65432 :=
  at189p11l10batch0Ok.2.1

theorem at189p11l10a18r65428 : Cell 189 823 11 10 18 false 65428 :=
  at189p11l10batch0Ok.2.2.1

theorem at189p11l10a18r65426 : Cell 189 823 11 10 18 false 65426 :=
  at189p11l10batch0Ok.2.2.2.1

theorem at189p11l10a18r65434 : Cell 189 823 11 10 18 false 65434 :=
  at189p11l10batch0Ok.2.2.2.2.1

theorem at189p11l10a18r65430 : Cell 189 823 11 10 18 false 65430 :=
  at189p11l10batch0Ok.2.2.2.2.2.1

theorem at189p11l10a18r65425 : Cell 189 823 11 10 18 false 65425 :=
  at189p11l10batch0Ok.2.2.2.2.2.2.1

theorem at189p11l10a18r65433 : Cell 189 823 11 10 18 false 65433 :=
  at189p11l10batch0Ok.2.2.2.2.2.2.2.1

theorem at189p11l10a18r65429 : Cell 189 823 11 10 18 false 65429 :=
  at189p11l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at189p11l10a18r65427 : Cell 189 823 11 10 18 false 65427 :=
  at189p11l10batch0Ok.2.2.2.2.2.2.2.2.2.1

private def at189p11l10batch1 : List Branch :=
  [⟨17, false, 65431, [], 0x0d8b158000001480000013800000⟩,
   ⟨17, true, 65424, [], 0x0d88⟩,
   ⟨17, true, 65432, [], 0x0e89⟩,
   ⟨17, true, 65428, [], 0x0e8b158000001480000013800000⟩,
   ⟨17, true, 65426, [], 0x0e89⟩,
   ⟨17, true, 65434, [], 0x0d88⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p11l10batch1Ok : proved 189 823 11 10 at189p11l10batch1 := by
  apply History.verify_sound (p := prefix11p10u189) prefix11p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at189p11l10a18r65431 : Cell 189 823 11 10 18 false 65431 :=
  at189p11l10batch1Ok.1

theorem at189p11l10m18r65424 : Cell 189 823 11 10 18 true 65424 :=
  at189p11l10batch1Ok.2.1

theorem at189p11l10m18r65432 : Cell 189 823 11 10 18 true 65432 :=
  at189p11l10batch1Ok.2.2.1

theorem at189p11l10m18r65428 : Cell 189 823 11 10 18 true 65428 :=
  at189p11l10batch1Ok.2.2.2.1

theorem at189p11l10m18r65426 : Cell 189 823 11 10 18 true 65426 :=
  at189p11l10batch1Ok.2.2.2.2.1

theorem at189p11l10m18r65434 : Cell 189 823 11 10 18 true 65434 :=
  at189p11l10batch1Ok.2.2.2.2.2.1

private def at189p11l10batch2 : List Branch :=
  [⟨17, true, 65430, [], 0x0d8d188000001780000016800000158000001480000013800000⟩,
   ⟨17, true, 65425, [], 0x0d89⟩,
   ⟨17, true, 65433, [], 0x0d89⟩,
   ⟨17, true, 65429, [], 0x0e8b1480000013800000⟩,
   ⟨17, true, 65427, [], 0x0f89⟩,
   ⟨17, true, 65431, [], 0x0e8a13800000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p11l10batch2Ok : proved 189 823 11 10 at189p11l10batch2 := by
  apply History.verify_sound (p := prefix11p10u189) prefix11p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at189p11l10m18r65430 : Cell 189 823 11 10 18 true 65430 :=
  at189p11l10batch2Ok.1

theorem at189p11l10m18r65425 : Cell 189 823 11 10 18 true 65425 :=
  at189p11l10batch2Ok.2.1

theorem at189p11l10m18r65433 : Cell 189 823 11 10 18 true 65433 :=
  at189p11l10batch2Ok.2.2.1

theorem at189p11l10m18r65429 : Cell 189 823 11 10 18 true 65429 :=
  at189p11l10batch2Ok.2.2.2.1

theorem at189p11l10m18r65427 : Cell 189 823 11 10 18 true 65427 :=
  at189p11l10batch2Ok.2.2.2.2.1

theorem at189p11l10m18r65431 : Cell 189 823 11 10 18 true 65431 :=
  at189p11l10batch2Ok.2.2.2.2.2.1

private def at189p12l10batch0 : List Branch :=
  [⟨17, false, 65430, [], 0x0e89⟩,
   ⟨17, false, 65429, [], 0x0e89⟩,
   ⟨17, true, 65428, [], 0x0e8a13800000⟩,
   ⟨17, true, 65430, [], 0x0e8b1480000013800000⟩,
   ⟨17, true, 65429, [], 0x0f8a13800000⟩,
   ⟨17, true, 65427, [], 0x0e89⟩,
   ⟨17, true, 65431, [], 0x0f89⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p12l10batch0Ok : proved 189 823 12 10 at189p12l10batch0 := by
  apply History.verify_sound (p := prefix12p10u189) prefix12p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at189p12l10a18r65430 : Cell 189 823 12 10 18 false 65430 :=
  at189p12l10batch0Ok.1

theorem at189p12l10a18r65429 : Cell 189 823 12 10 18 false 65429 :=
  at189p12l10batch0Ok.2.1

theorem at189p12l10m18r65428 : Cell 189 823 12 10 18 true 65428 :=
  at189p12l10batch0Ok.2.2.1

theorem at189p12l10m18r65430 : Cell 189 823 12 10 18 true 65430 :=
  at189p12l10batch0Ok.2.2.2.1

theorem at189p12l10m18r65429 : Cell 189 823 12 10 18 true 65429 :=
  at189p12l10batch0Ok.2.2.2.2.1

theorem at189p12l10m18r65427 : Cell 189 823 12 10 18 true 65427 :=
  at189p12l10batch0Ok.2.2.2.2.2.1

theorem at189p12l10m18r65431 : Cell 189 823 12 10 18 true 65431 :=
  at189p12l10batch0Ok.2.2.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
