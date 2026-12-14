module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAF
public import Level.Count.Angles.PrefixAJ
public import Level.Count.Angles.PrefixBG
public import Level.Count.Angles.PrefixAR
public import Level.Count.Angles.PrefixP
public import Level.Count.Angles.PrefixBI
public import Level.Count.Angles.PrefixBK
public import Level.Count.Angles.PrefixU

/-! # The unmarked estimate at binary skip 181 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at181p8l10batch0 : List Branch :=
  [⟨17, false, 65432, [], 0x0e83⟩,
   ⟨17, false, 65436, [], 0x0d83⟩,
   ⟨17, false, 65450, [], 0x107b⟩,
   ⟨17, false, 65434, [], 0x0f83⟩,
   ⟨17, false, 65430, [], 0x0d83⟩,
   ⟨17, false, 65433, [], 0x0d85137b0000⟩,
   ⟨17, false, 65429, [], 0x0c84⟩,
   ⟨17, false, 65437, [], 0x0f80⟩,
   ⟨17, false, 65435, [], 0x0d85147b0000137b0000⟩,
   ⟨17, false, 65431, [], 0x0e83⟩,
   ⟨17, true, 65432, [], 0x0f84⟩,
   ⟨17, true, 65428, [], 0x0c84⟩,
   ⟨17, true, 65436, [], 0x0e84⟩,
   ⟨11, true, 26, [], 0x0c7f⟩,
   ⟨17, true, 65434, [], 0x0e85137b0000⟩,
   ⟨17, true, 65430, [], 0x0d84⟩,
   ⟨17, true, 65438, [], 0x0c84⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p8l10batch0Ok : proved 181 823 8 10 at181p8l10batch0 := by
  apply History.verify_sound (p := prefix8p10u181) prefix8p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at181p8l10a18r65432 : Cell 181 823 8 10 18 false 65432 :=
  at181p8l10batch0Ok.1

theorem at181p8l10a18r65436 : Cell 181 823 8 10 18 false 65436 :=
  at181p8l10batch0Ok.2.1

theorem at181p8l10a18r65450 : Cell 181 823 8 10 18 false 65450 :=
  at181p8l10batch0Ok.2.2.1

theorem at181p8l10a18r65434 : Cell 181 823 8 10 18 false 65434 :=
  at181p8l10batch0Ok.2.2.2.1

theorem at181p8l10a18r65430 : Cell 181 823 8 10 18 false 65430 :=
  at181p8l10batch0Ok.2.2.2.2.1

theorem at181p8l10a18r65433 : Cell 181 823 8 10 18 false 65433 :=
  at181p8l10batch0Ok.2.2.2.2.2.1

theorem at181p8l10a18r65429 : Cell 181 823 8 10 18 false 65429 :=
  at181p8l10batch0Ok.2.2.2.2.2.2.1

theorem at181p8l10a18r65437 : Cell 181 823 8 10 18 false 65437 :=
  at181p8l10batch0Ok.2.2.2.2.2.2.2.1

theorem at181p8l10a18r65435 : Cell 181 823 8 10 18 false 65435 :=
  at181p8l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at181p8l10a18r65431 : Cell 181 823 8 10 18 false 65431 :=
  at181p8l10batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at181p8l10m18r65432 : Cell 181 823 8 10 18 true 65432 :=
  at181p8l10batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at181p8l10m18r65428 : Cell 181 823 8 10 18 true 65428 :=
  at181p8l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p8l10m18r65436 : Cell 181 823 8 10 18 true 65436 :=
  at181p8l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p8l10m12r26 : Cell 181 823 8 10 12 true 26 :=
  at181p8l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p8l10m18r65434 : Cell 181 823 8 10 18 true 65434 :=
  at181p8l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p8l10m18r65430 : Cell 181 823 8 10 18 true 65430 :=
  at181p8l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p8l10m18r65438 : Cell 181 823 8 10 18 true 65438 :=
  at181p8l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private def at181p8l10batch1 : List Branch :=
  [⟨17, true, 65433, [], 0x0e85137b0000⟩,
   ⟨17, true, 65429, [], 0x0d83⟩,
   ⟨17, true, 65437, [], 0x0d84⟩,
   ⟨13, true, 267, [], 0x0c7b⟩,
   ⟨17, true, 65435, [], 0x0e84⟩,
   ⟨17, true, 65431, [], 0x0e84⟩,
   ⟨15, true, 5135, [], 0x0d7b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p8l10batch1Ok : proved 181 823 8 10 at181p8l10batch1 := by
  apply History.verify_sound (p := prefix8p10u181) prefix8p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at181p8l10m18r65433 : Cell 181 823 8 10 18 true 65433 :=
  at181p8l10batch1Ok.1

theorem at181p8l10m18r65429 : Cell 181 823 8 10 18 true 65429 :=
  at181p8l10batch1Ok.2.1

theorem at181p8l10m18r65437 : Cell 181 823 8 10 18 true 65437 :=
  at181p8l10batch1Ok.2.2.1

theorem at181p8l10m14r267 : Cell 181 823 8 10 14 true 267 :=
  at181p8l10batch1Ok.2.2.2.1

theorem at181p8l10m18r65435 : Cell 181 823 8 10 18 true 65435 :=
  at181p8l10batch1Ok.2.2.2.2.1

theorem at181p8l10m18r65431 : Cell 181 823 8 10 18 true 65431 :=
  at181p8l10batch1Ok.2.2.2.2.2.1

theorem at181p8l10m16r5135 : Cell 181 823 8 10 16 true 5135 :=
  at181p8l10batch1Ok.2.2.2.2.2.2.1

private def at181p9l10batch0 : List Branch :=
  [⟨17, false, 65432, [], 0x0d84⟩,
   ⟨17, false, 65436, [], 0x0c84⟩,
   ⟨17, false, 65450, [], 0x0f7b⟩,
   ⟨17, false, 65434, [], 0x0d84⟩,
   ⟨17, false, 65430, [], 0x0d84⟩,
   ⟨17, false, 65433, [], 0x0e84⟩,
   ⟨17, false, 65429, [], 0x0d82⟩,
   ⟨17, false, 65437, [], 0x0c84⟩,
   ⟨17, false, 65435, [], 0x0d84⟩,
   ⟨17, false, 65431, [], 0x0d84⟩,
   ⟨17, true, 65432, [], 0x0e84⟩,
   ⟨17, true, 65428, [], 0x0d82⟩,
   ⟨17, true, 65436, [], 0x0e83⟩,
   ⟨11, true, 26, [], 0x0c80⟩,
   ⟨17, true, 65434, [], 0x0f84⟩,
   ⟨17, true, 65430, [], 0x0e82⟩,
   ⟨17, true, 65438, [], 0x0c83⟩,
   ⟨17, true, 65433, [], 0x0e85147b0000137b0000⟩,
   ⟨17, true, 65429, [], 0x0c84⟩,
   ⟨17, true, 65437, [], 0x0d83⟩,
   ⟨13, true, 267, [], 0x0c7b⟩,
   ⟨17, true, 65435, [], 0x0e85137b0000⟩,
   ⟨17, true, 65431, [], 0x0e83⟩,
   ⟨15, true, 5135, [], 0x0d7b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p9l10batch0Ok : proved 181 823 9 10 at181p9l10batch0 := by
  apply History.verify_sound (p := prefix9p10u181) prefix9p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at181p9l10a18r65432 : Cell 181 823 9 10 18 false 65432 :=
  at181p9l10batch0Ok.1

theorem at181p9l10a18r65436 : Cell 181 823 9 10 18 false 65436 :=
  at181p9l10batch0Ok.2.1

theorem at181p9l10a18r65450 : Cell 181 823 9 10 18 false 65450 :=
  at181p9l10batch0Ok.2.2.1

theorem at181p9l10a18r65434 : Cell 181 823 9 10 18 false 65434 :=
  at181p9l10batch0Ok.2.2.2.1

theorem at181p9l10a18r65430 : Cell 181 823 9 10 18 false 65430 :=
  at181p9l10batch0Ok.2.2.2.2.1

theorem at181p9l10a18r65433 : Cell 181 823 9 10 18 false 65433 :=
  at181p9l10batch0Ok.2.2.2.2.2.1

theorem at181p9l10a18r65429 : Cell 181 823 9 10 18 false 65429 :=
  at181p9l10batch0Ok.2.2.2.2.2.2.1

theorem at181p9l10a18r65437 : Cell 181 823 9 10 18 false 65437 :=
  at181p9l10batch0Ok.2.2.2.2.2.2.2.1

theorem at181p9l10a18r65435 : Cell 181 823 9 10 18 false 65435 :=
  at181p9l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at181p9l10a18r65431 : Cell 181 823 9 10 18 false 65431 :=
  at181p9l10batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at181p9l10m18r65432 : Cell 181 823 9 10 18 true 65432 :=
  at181p9l10batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at181p9l10m18r65428 : Cell 181 823 9 10 18 true 65428 :=
  at181p9l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p9l10m18r65436 : Cell 181 823 9 10 18 true 65436 :=
  at181p9l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p9l10m12r26 : Cell 181 823 9 10 12 true 26 :=
  at181p9l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p9l10m18r65434 : Cell 181 823 9 10 18 true 65434 :=
  at181p9l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p9l10m18r65430 : Cell 181 823 9 10 18 true 65430 :=
  at181p9l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p9l10m18r65438 : Cell 181 823 9 10 18 true 65438 :=
  at181p9l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p9l10m18r65433 : Cell 181 823 9 10 18 true 65433 :=
  at181p9l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p9l10m18r65429 : Cell 181 823 9 10 18 true 65429 :=
  at181p9l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p9l10m18r65437 : Cell 181 823 9 10 18 true 65437 :=
  at181p9l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p9l10m14r267 : Cell 181 823 9 10 14 true 267 :=
  at181p9l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p9l10m18r65435 : Cell 181 823 9 10 18 true 65435 :=
  at181p9l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p9l10m18r65431 : Cell 181 823 9 10 18 true 65431 :=
  at181p9l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p9l10m16r5135 : Cell 181 823 9 10 16 true 5135 :=
  at181p9l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private def at181p10l10batch0 : List Branch :=
  [⟨17, false, 65432, [], 0x0d85147b0000137b0000⟩,
   ⟨17, false, 65434, [], 0x0d85137b0000⟩,
   ⟨17, false, 65433, [], 0x0d84⟩,
   ⟨17, true, 65432, [], 0x0f83⟩,
   ⟨17, true, 65434, [], 0x0f84137b0000⟩,
   ⟨17, true, 65433, [], 0x0f84⟩,
   ⟨17, true, 65435, [], 0x0e84⟩,
   ⟨17, true, 65431, [], 0x0e84⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p10l10batch0Ok : proved 181 823 10 10 at181p10l10batch0 := by
  apply History.verify_sound (p := prefix10p10u181) prefix10p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at181p10l10a18r65432 : Cell 181 823 10 10 18 false 65432 :=
  at181p10l10batch0Ok.1

theorem at181p10l10a18r65434 : Cell 181 823 10 10 18 false 65434 :=
  at181p10l10batch0Ok.2.1

theorem at181p10l10a18r65433 : Cell 181 823 10 10 18 false 65433 :=
  at181p10l10batch0Ok.2.2.1

theorem at181p10l10m18r65432 : Cell 181 823 10 10 18 true 65432 :=
  at181p10l10batch0Ok.2.2.2.1

theorem at181p10l10m18r65434 : Cell 181 823 10 10 18 true 65434 :=
  at181p10l10batch0Ok.2.2.2.2.1

theorem at181p10l10m18r65433 : Cell 181 823 10 10 18 true 65433 :=
  at181p10l10batch0Ok.2.2.2.2.2.1

theorem at181p10l10m18r65435 : Cell 181 823 10 10 18 true 65435 :=
  at181p10l10batch0Ok.2.2.2.2.2.2.1

theorem at181p10l10m18r65431 : Cell 181 823 10 10 18 true 65431 :=
  at181p10l10batch0Ok.2.2.2.2.2.2.2.1

private def at181p11l10batch0 : List Branch :=
  [⟨17, false, 65432, [], 0x0d84⟩,
   ⟨17, false, 65434, [], 0x0d84⟩,
   ⟨17, false, 65433, [], 0x0e83⟩,
   ⟨17, true, 65432, [], 0x0e84⟩,
   ⟨17, true, 65434, [], 0x0e84⟩,
   ⟨17, true, 65433, [], 0x0e84137b0000⟩,
   ⟨17, true, 65435, [], 0x0e83⟩,
   ⟨17, true, 65431, [], 0x0f82⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p11l10batch0Ok : proved 181 823 11 10 at181p11l10batch0 := by
  apply History.verify_sound (p := prefix11p10u181) prefix11p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at181p11l10a18r65432 : Cell 181 823 11 10 18 false 65432 :=
  at181p11l10batch0Ok.1

theorem at181p11l10a18r65434 : Cell 181 823 11 10 18 false 65434 :=
  at181p11l10batch0Ok.2.1

theorem at181p11l10a18r65433 : Cell 181 823 11 10 18 false 65433 :=
  at181p11l10batch0Ok.2.2.1

theorem at181p11l10m18r65432 : Cell 181 823 11 10 18 true 65432 :=
  at181p11l10batch0Ok.2.2.2.1

theorem at181p11l10m18r65434 : Cell 181 823 11 10 18 true 65434 :=
  at181p11l10batch0Ok.2.2.2.2.1

theorem at181p11l10m18r65433 : Cell 181 823 11 10 18 true 65433 :=
  at181p11l10batch0Ok.2.2.2.2.2.1

theorem at181p11l10m18r65435 : Cell 181 823 11 10 18 true 65435 :=
  at181p11l10batch0Ok.2.2.2.2.2.2.1

theorem at181p11l10m18r65431 : Cell 181 823 11 10 18 true 65431 :=
  at181p11l10batch0Ok.2.2.2.2.2.2.2.1

private def at181p5l9batch0 : List Branch :=
  [⟨17, false, 65436, [], 0x0e82⟩,
   ⟨17, false, 65450, [], 0x107b⟩,
   ⟨17, false, 65430, [], 0x0d83⟩,
   ⟨17, false, 65429, [], 0x0c84⟩,
   ⟨17, false, 65437, [], 0x0c83⟩,
   ⟨17, false, 65435, [], 0x0e83⟩,
   ⟨17, false, 65431, [], 0x0f82⟩,
   ⟨17, true, 65428, [], 0x0c84⟩,
   ⟨17, true, 65436, [], 0x0e84⟩,
   ⟨11, true, 26, [], 0x0d7b0e7b0e7b00000000⟩,
   ⟨17, true, 65430, [], 0x0e83⟩,
   ⟨17, true, 65438, [], 0x0c84⟩,
   ⟨17, true, 65429, [], 0x0d83⟩,
   ⟨17, true, 65437, [], 0x0d83⟩,
   ⟨13, true, 267, [], 0x0d7b⟩,
   ⟨15, true, 5135, [], 0x0e7b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p5l9batch0Ok : proved 181 823 5 9 at181p5l9batch0 := by
  apply History.verify_sound (p := prefix5p9u181) prefix5p9u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at181p5l9a18r65436 : Cell 181 823 5 9 18 false 65436 :=
  at181p5l9batch0Ok.1

theorem at181p5l9a18r65450 : Cell 181 823 5 9 18 false 65450 :=
  at181p5l9batch0Ok.2.1

theorem at181p5l9a18r65430 : Cell 181 823 5 9 18 false 65430 :=
  at181p5l9batch0Ok.2.2.1

theorem at181p5l9a18r65429 : Cell 181 823 5 9 18 false 65429 :=
  at181p5l9batch0Ok.2.2.2.1

theorem at181p5l9a18r65437 : Cell 181 823 5 9 18 false 65437 :=
  at181p5l9batch0Ok.2.2.2.2.1

theorem at181p5l9a18r65435 : Cell 181 823 5 9 18 false 65435 :=
  at181p5l9batch0Ok.2.2.2.2.2.1

theorem at181p5l9a18r65431 : Cell 181 823 5 9 18 false 65431 :=
  at181p5l9batch0Ok.2.2.2.2.2.2.1

theorem at181p5l9m18r65428 : Cell 181 823 5 9 18 true 65428 :=
  at181p5l9batch0Ok.2.2.2.2.2.2.2.1

theorem at181p5l9m18r65436 : Cell 181 823 5 9 18 true 65436 :=
  at181p5l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at181p5l9m12r26 : Cell 181 823 5 9 12 true 26 :=
  at181p5l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at181p5l9m18r65430 : Cell 181 823 5 9 18 true 65430 :=
  at181p5l9batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at181p5l9m18r65438 : Cell 181 823 5 9 18 true 65438 :=
  at181p5l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p5l9m18r65429 : Cell 181 823 5 9 18 true 65429 :=
  at181p5l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p5l9m18r65437 : Cell 181 823 5 9 18 true 65437 :=
  at181p5l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p5l9m14r267 : Cell 181 823 5 9 14 true 267 :=
  at181p5l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p5l9m16r5135 : Cell 181 823 5 9 16 true 5135 :=
  at181p5l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p5l9a18r65432 : Cell 181 823 5 9 18 false 65432 :=
  (Cell.halves (i := 5) (l := 9) at181p10l10a18r65432 at181p11l10a18r65432)

theorem at181p5l9a18r65434 : Cell 181 823 5 9 18 false 65434 :=
  (Cell.halves (i := 5) (l := 9) at181p10l10a18r65434 at181p11l10a18r65434)

theorem at181p5l9a18r65433 : Cell 181 823 5 9 18 false 65433 :=
  (Cell.halves (i := 5) (l := 9) at181p10l10a18r65433 at181p11l10a18r65433)

theorem at181p5l9m18r65432 : Cell 181 823 5 9 18 true 65432 :=
  (Cell.halves (i := 5) (l := 9) at181p10l10m18r65432 at181p11l10m18r65432)

theorem at181p5l9m18r65434 : Cell 181 823 5 9 18 true 65434 :=
  (Cell.halves (i := 5) (l := 9) at181p10l10m18r65434 at181p11l10m18r65434)

theorem at181p5l9m18r65433 : Cell 181 823 5 9 18 true 65433 :=
  (Cell.halves (i := 5) (l := 9) at181p10l10m18r65433 at181p11l10m18r65433)

theorem at181p5l9m18r65435 : Cell 181 823 5 9 18 true 65435 :=
  (Cell.halves (i := 5) (l := 9) at181p10l10m18r65435 at181p11l10m18r65435)

theorem at181p5l9m18r65431 : Cell 181 823 5 9 18 true 65431 :=
  (Cell.halves (i := 5) (l := 9) at181p10l10m18r65431 at181p11l10m18r65431)

private def at181p12l10batch0 : List Branch :=
  [⟨17, true, 65432, [], 0x0d85137b0000⟩,
   ⟨17, true, 65436, [], 0x0e82⟩,
   ⟨17, true, 65434, [], 0x0d86157b0000147b0000137b0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p12l10batch0Ok : proved 181 823 12 10 at181p12l10batch0 := by
  apply History.verify_sound (p := prefix12p10u181) prefix12p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at181p12l10m18r65432 : Cell 181 823 12 10 18 true 65432 :=
  at181p12l10batch0Ok.1

theorem at181p12l10m18r65436 : Cell 181 823 12 10 18 true 65436 :=
  at181p12l10batch0Ok.2.1

theorem at181p12l10m18r65434 : Cell 181 823 12 10 18 true 65434 :=
  at181p12l10batch0Ok.2.2.1

private def at181p13l10batch0 : List Branch :=
  [⟨17, true, 65432, [], 0x0e84⟩,
   ⟨17, true, 65436, [], 0x0d84⟩,
   ⟨17, true, 65434, [], 0x0e84⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p13l10batch0Ok : proved 181 823 13 10 at181p13l10batch0 := by
  apply History.verify_sound (p := prefix13p10u181) prefix13p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at181p13l10m18r65432 : Cell 181 823 13 10 18 true 65432 :=
  at181p13l10batch0Ok.1

theorem at181p13l10m18r65436 : Cell 181 823 13 10 18 true 65436 :=
  at181p13l10batch0Ok.2.1

theorem at181p13l10m18r65434 : Cell 181 823 13 10 18 true 65434 :=
  at181p13l10batch0Ok.2.2.1

private def at181p6l9batch0 : List Branch :=
  [⟨17, false, 65432, [], 0x0e83⟩,
   ⟨17, false, 65436, [], 0x0d83⟩,
   ⟨17, false, 65450, [], 0x0f7b⟩,
   ⟨17, false, 65434, [], 0x0e83⟩,
   ⟨17, false, 65430, [], 0x0c84⟩,
   ⟨17, false, 65433, [], 0x0e83⟩,
   ⟨17, false, 65429, [], 0x0c83⟩,
   ⟨17, false, 65437, [], 0x0c84⟩,
   ⟨17, false, 65435, [], 0x0e83⟩,
   ⟨17, false, 65431, [], 0x0d83⟩,
   ⟨17, true, 65428, [], 0x0c83⟩,
   ⟨11, true, 26, [], 0x0c80⟩,
   ⟨17, true, 65430, [], 0x0d84⟩,
   ⟨17, true, 65438, [], 0x0d82⟩,
   ⟨17, true, 65433, [], 0x0f84⟩,
   ⟨17, true, 65429, [], 0x0d82⟩,
   ⟨17, true, 65437, [], 0x0d84⟩,
   ⟨13, true, 267, [], 0x0c7b⟩,
   ⟨17, true, 65435, [], 0x0e84⟩,
   ⟨17, true, 65431, [], 0x0e84⟩,
   ⟨15, true, 5135, [], 0x0d7b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p6l9batch0Ok : proved 181 823 6 9 at181p6l9batch0 := by
  apply History.verify_sound (p := prefix6p9u181) prefix6p9u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at181p6l9a18r65432 : Cell 181 823 6 9 18 false 65432 :=
  at181p6l9batch0Ok.1

theorem at181p6l9a18r65436 : Cell 181 823 6 9 18 false 65436 :=
  at181p6l9batch0Ok.2.1

theorem at181p6l9a18r65450 : Cell 181 823 6 9 18 false 65450 :=
  at181p6l9batch0Ok.2.2.1

theorem at181p6l9a18r65434 : Cell 181 823 6 9 18 false 65434 :=
  at181p6l9batch0Ok.2.2.2.1

theorem at181p6l9a18r65430 : Cell 181 823 6 9 18 false 65430 :=
  at181p6l9batch0Ok.2.2.2.2.1

theorem at181p6l9a18r65433 : Cell 181 823 6 9 18 false 65433 :=
  at181p6l9batch0Ok.2.2.2.2.2.1

theorem at181p6l9a18r65429 : Cell 181 823 6 9 18 false 65429 :=
  at181p6l9batch0Ok.2.2.2.2.2.2.1

theorem at181p6l9a18r65437 : Cell 181 823 6 9 18 false 65437 :=
  at181p6l9batch0Ok.2.2.2.2.2.2.2.1

theorem at181p6l9a18r65435 : Cell 181 823 6 9 18 false 65435 :=
  at181p6l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at181p6l9a18r65431 : Cell 181 823 6 9 18 false 65431 :=
  at181p6l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at181p6l9m18r65428 : Cell 181 823 6 9 18 true 65428 :=
  at181p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at181p6l9m12r26 : Cell 181 823 6 9 12 true 26 :=
  at181p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p6l9m18r65430 : Cell 181 823 6 9 18 true 65430 :=
  at181p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p6l9m18r65438 : Cell 181 823 6 9 18 true 65438 :=
  at181p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p6l9m18r65433 : Cell 181 823 6 9 18 true 65433 :=
  at181p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p6l9m18r65429 : Cell 181 823 6 9 18 true 65429 :=
  at181p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p6l9m18r65437 : Cell 181 823 6 9 18 true 65437 :=
  at181p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p6l9m14r267 : Cell 181 823 6 9 14 true 267 :=
  at181p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p6l9m18r65435 : Cell 181 823 6 9 18 true 65435 :=
  at181p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p6l9m18r65431 : Cell 181 823 6 9 18 true 65431 :=
  at181p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p6l9m16r5135 : Cell 181 823 6 9 16 true 5135 :=
  at181p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p6l9m18r65432 : Cell 181 823 6 9 18 true 65432 :=
  (Cell.halves (i := 6) (l := 9) at181p12l10m18r65432 at181p13l10m18r65432)

theorem at181p6l9m18r65436 : Cell 181 823 6 9 18 true 65436 :=
  (Cell.halves (i := 6) (l := 9) at181p12l10m18r65436 at181p13l10m18r65436)

theorem at181p6l9m18r65434 : Cell 181 823 6 9 18 true 65434 :=
  (Cell.halves (i := 6) (l := 9) at181p12l10m18r65434 at181p13l10m18r65434)

end CollatzLocal.Narrow.TwinClaim
end
