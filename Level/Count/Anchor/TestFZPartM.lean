module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBA
public import Level.Count.Angles.PrefixBB
public import Level.Count.Angles.PrefixAE
public import Level.Count.Angles.PrefixBR
public import Level.Count.Angles.PrefixBT
public import Level.Count.Angles.PrefixAI
public import Level.Count.Angles.PrefixCH
public import Level.Count.Angles.PrefixCI
public import Level.Count.Angles.PrefixAN
public import Level.Count.Angles.PrefixAQ
public import Level.Count.Angles.PrefixO

/-! # The unmarked estimate at binary skip 181 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at181p16l10batch0 : List Branch :=
  [⟨17, true, 65430, [], 0x0c84137b0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p16l10batch0Ok : proved 181 823 16 10 at181p16l10batch0 := by
  apply History.verify_sound (p := prefix16p10u181) prefix16p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at181p16l10m18r65430 : Cell 181 823 16 10 18 true 65430 :=
  at181p16l10batch0Ok.1

private def at181p17l10batch0 : List Branch :=
  [⟨17, true, 65430, [], 0x0c84⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p17l10batch0Ok : proved 181 823 17 10 at181p17l10batch0 := by
  apply History.verify_sound (p := prefix17p10u181) prefix17p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at181p17l10m18r65430 : Cell 181 823 17 10 18 true 65430 :=
  at181p17l10batch0Ok.1

private def at181p8l9batch0 : List Branch :=
  [⟨17, false, 65432, [], 0x0d84⟩,
   ⟨17, false, 65436, [], 0x0c84⟩,
   ⟨17, false, 65434, [], 0x0d84⟩,
   ⟨17, false, 65433, [], 0x0e82⟩,
   ⟨17, false, 65427, [], 0x0b83⟩,
   ⟨17, false, 65435, [], 0x0e82⟩,
   ⟨17, false, 65431, [], 0x0d83⟩,
   ⟨17, true, 65432, [], 0x0e83⟩,
   ⟨17, true, 65436, [], 0x0e83⟩,
   ⟨17, true, 65434, [], 0x0f83⟩,
   ⟨17, true, 65438, [], 0x0c83⟩,
   ⟨17, true, 65433, [], 0x0f83⟩,
   ⟨17, true, 65437, [], 0x0d83⟩,
   ⟨17, true, 65435, [], 0x0e83⟩,
   ⟨17, true, 65431, [], 0x0d83⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p8l9batch0Ok : proved 181 823 8 9 at181p8l9batch0 := by
  apply History.verify_sound (p := prefix8p9u181) prefix8p9u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at181p8l9a18r65432 : Cell 181 823 8 9 18 false 65432 :=
  at181p8l9batch0Ok.1

theorem at181p8l9a18r65436 : Cell 181 823 8 9 18 false 65436 :=
  at181p8l9batch0Ok.2.1

theorem at181p8l9a18r65434 : Cell 181 823 8 9 18 false 65434 :=
  at181p8l9batch0Ok.2.2.1

theorem at181p8l9a18r65433 : Cell 181 823 8 9 18 false 65433 :=
  at181p8l9batch0Ok.2.2.2.1

theorem at181p8l9a18r65427 : Cell 181 823 8 9 18 false 65427 :=
  at181p8l9batch0Ok.2.2.2.2.1

theorem at181p8l9a18r65435 : Cell 181 823 8 9 18 false 65435 :=
  at181p8l9batch0Ok.2.2.2.2.2.1

theorem at181p8l9a18r65431 : Cell 181 823 8 9 18 false 65431 :=
  at181p8l9batch0Ok.2.2.2.2.2.2.1

theorem at181p8l9m18r65432 : Cell 181 823 8 9 18 true 65432 :=
  at181p8l9batch0Ok.2.2.2.2.2.2.2.1

theorem at181p8l9m18r65436 : Cell 181 823 8 9 18 true 65436 :=
  at181p8l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at181p8l9m18r65434 : Cell 181 823 8 9 18 true 65434 :=
  at181p8l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at181p8l9m18r65438 : Cell 181 823 8 9 18 true 65438 :=
  at181p8l9batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at181p8l9m18r65433 : Cell 181 823 8 9 18 true 65433 :=
  at181p8l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p8l9m18r65437 : Cell 181 823 8 9 18 true 65437 :=
  at181p8l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p8l9m18r65435 : Cell 181 823 8 9 18 true 65435 :=
  at181p8l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p8l9m18r65431 : Cell 181 823 8 9 18 true 65431 :=
  at181p8l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p8l9m18r65430 : Cell 181 823 8 9 18 true 65430 :=
  (Cell.halves (i := 8) (l := 9) at181p16l10m18r65430 at181p17l10m18r65430)

private def at181p18l10batch0 : List Branch :=
  [⟨17, false, 65431, [], 0x0c84⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p18l10batch0Ok : proved 181 823 18 10 at181p18l10batch0 := by
  apply History.verify_sound (p := prefix18p10u181) prefix18p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at181p18l10a18r65431 : Cell 181 823 18 10 18 false 65431 :=
  at181p18l10batch0Ok.1

private def at181p19l10batch0 : List Branch :=
  [⟨17, false, 65431, [], 0x0e80⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p19l10batch0Ok : proved 181 823 19 10 at181p19l10batch0 := by
  apply History.verify_sound (p := prefix19p10u181) prefix19p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at181p19l10a18r65431 : Cell 181 823 19 10 18 false 65431 :=
  at181p19l10batch0Ok.1

private def at181p9l9batch0 : List Branch :=
  [⟨17, false, 65432, [], 0x0e82⟩,
   ⟨17, false, 65436, [], 0x0d82⟩,
   ⟨17, false, 65434, [], 0x0e82⟩,
   ⟨17, false, 65433, [], 0x0d83⟩,
   ⟨17, false, 65427, [], 0x0b84⟩,
   ⟨17, false, 65435, [], 0x0d83⟩,
   ⟨17, true, 65432, [], 0x0d84⟩,
   ⟨17, true, 65436, [], 0x0d84⟩,
   ⟨17, true, 65434, [], 0x0e84⟩,
   ⟨17, true, 65430, [], 0x0c83⟩,
   ⟨17, true, 65438, [], 0x0d81⟩,
   ⟨17, true, 65433, [], 0x0e83⟩,
   ⟨17, true, 65437, [], 0x0c83⟩,
   ⟨17, true, 65435, [], 0x0e83⟩,
   ⟨17, true, 65431, [], 0x0e82⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p9l9batch0Ok : proved 181 823 9 9 at181p9l9batch0 := by
  apply History.verify_sound (p := prefix9p9u181) prefix9p9u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at181p9l9a18r65432 : Cell 181 823 9 9 18 false 65432 :=
  at181p9l9batch0Ok.1

theorem at181p9l9a18r65436 : Cell 181 823 9 9 18 false 65436 :=
  at181p9l9batch0Ok.2.1

theorem at181p9l9a18r65434 : Cell 181 823 9 9 18 false 65434 :=
  at181p9l9batch0Ok.2.2.1

theorem at181p9l9a18r65433 : Cell 181 823 9 9 18 false 65433 :=
  at181p9l9batch0Ok.2.2.2.1

theorem at181p9l9a18r65427 : Cell 181 823 9 9 18 false 65427 :=
  at181p9l9batch0Ok.2.2.2.2.1

theorem at181p9l9a18r65435 : Cell 181 823 9 9 18 false 65435 :=
  at181p9l9batch0Ok.2.2.2.2.2.1

theorem at181p9l9m18r65432 : Cell 181 823 9 9 18 true 65432 :=
  at181p9l9batch0Ok.2.2.2.2.2.2.1

theorem at181p9l9m18r65436 : Cell 181 823 9 9 18 true 65436 :=
  at181p9l9batch0Ok.2.2.2.2.2.2.2.1

theorem at181p9l9m18r65434 : Cell 181 823 9 9 18 true 65434 :=
  at181p9l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at181p9l9m18r65430 : Cell 181 823 9 9 18 true 65430 :=
  at181p9l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at181p9l9m18r65438 : Cell 181 823 9 9 18 true 65438 :=
  at181p9l9batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at181p9l9m18r65433 : Cell 181 823 9 9 18 true 65433 :=
  at181p9l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p9l9m18r65437 : Cell 181 823 9 9 18 true 65437 :=
  at181p9l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p9l9m18r65435 : Cell 181 823 9 9 18 true 65435 :=
  at181p9l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p9l9m18r65431 : Cell 181 823 9 9 18 true 65431 :=
  at181p9l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p9l9a18r65431 : Cell 181 823 9 9 18 false 65431 :=
  (Cell.halves (i := 9) (l := 9) at181p18l10a18r65431 at181p19l10a18r65431)

private def at181p20l10batch0 : List Branch :=
  [⟨17, true, 65436, [], 0x0f81⟩,
   ⟨17, true, 65434, [], 0x0c85137b0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p20l10batch0Ok : proved 181 823 20 10 at181p20l10batch0 := by
  apply History.verify_sound (p := prefix20p10u181) prefix20p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at181p20l10m18r65436 : Cell 181 823 20 10 18 true 65436 :=
  at181p20l10batch0Ok.1

theorem at181p20l10m18r65434 : Cell 181 823 20 10 18 true 65434 :=
  at181p20l10batch0Ok.2.1

private def at181p21l10batch0 : List Branch :=
  [⟨17, true, 65436, [], 0x0c84⟩,
   ⟨17, true, 65434, [], 0x0d84⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p21l10batch0Ok : proved 181 823 21 10 at181p21l10batch0 := by
  apply History.verify_sound (p := prefix21p10u181) prefix21p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at181p21l10m18r65436 : Cell 181 823 21 10 18 true 65436 :=
  at181p21l10batch0Ok.1

theorem at181p21l10m18r65434 : Cell 181 823 21 10 18 true 65434 :=
  at181p21l10batch0Ok.2.1

private def at181p10l9batch0 : List Branch :=
  [⟨17, true, 65432, [], 0x0e82⟩,
   ⟨17, true, 65433, [], 0x0d84⟩,
   ⟨17, true, 65435, [], 0x0d84⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p10l9batch0Ok : proved 181 823 10 9 at181p10l9batch0 := by
  apply History.verify_sound (p := prefix10p9u181) prefix10p9u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at181p10l9m18r65432 : Cell 181 823 10 9 18 true 65432 :=
  at181p10l9batch0Ok.1

theorem at181p10l9m18r65433 : Cell 181 823 10 9 18 true 65433 :=
  at181p10l9batch0Ok.2.1

theorem at181p10l9m18r65435 : Cell 181 823 10 9 18 true 65435 :=
  at181p10l9batch0Ok.2.2.1

theorem at181p10l9m18r65436 : Cell 181 823 10 9 18 true 65436 :=
  (Cell.halves (i := 10) (l := 9) at181p20l10m18r65436 at181p21l10m18r65436)

theorem at181p10l9m18r65434 : Cell 181 823 10 9 18 true 65434 :=
  (Cell.halves (i := 10) (l := 9) at181p20l10m18r65434 at181p21l10m18r65434)

private def at181p11l9batch0 : List Branch :=
  [⟨17, true, 65432, [], 0x0d83⟩,
   ⟨17, true, 65436, [], 0x0d83⟩,
   ⟨17, true, 65434, [], 0x0e83⟩,
   ⟨17, true, 65433, [], 0x0e82⟩,
   ⟨17, true, 65435, [], 0x0e82⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p11l9batch0Ok : proved 181 823 11 9 at181p11l9batch0 := by
  apply History.verify_sound (p := prefix11p9u181) prefix11p9u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at181p11l9m18r65432 : Cell 181 823 11 9 18 true 65432 :=
  at181p11l9batch0Ok.1

theorem at181p11l9m18r65436 : Cell 181 823 11 9 18 true 65436 :=
  at181p11l9batch0Ok.2.1

theorem at181p11l9m18r65434 : Cell 181 823 11 9 18 true 65434 :=
  at181p11l9batch0Ok.2.2.1

theorem at181p11l9m18r65433 : Cell 181 823 11 9 18 true 65433 :=
  at181p11l9batch0Ok.2.2.2.1

theorem at181p11l9m18r65435 : Cell 181 823 11 9 18 true 65435 :=
  at181p11l9batch0Ok.2.2.2.2.1

private def at181p5l8batch0 : List Branch :=
  [⟨17, false, 65432, [], 0x0d83⟩,
   ⟨17, false, 65436, [], 0x0c83⟩,
   ⟨17, false, 65434, [], 0x0d83⟩,
   ⟨17, false, 65433, [], 0x0d83⟩,
   ⟨17, false, 65427, [], 0x0e7f⟩,
   ⟨17, false, 65435, [], 0x0d83⟩,
   ⟨17, false, 65431, [], 0x0d83⟩,
   ⟨17, true, 65430, [], 0x0d83⟩,
   ⟨17, true, 65438, [], 0x0c83⟩,
   ⟨17, true, 65437, [], 0x0e82⟩,
   ⟨17, true, 65431, [], 0x0d83⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p5l8batch0Ok : proved 181 823 5 8 at181p5l8batch0 := by
  apply History.verify_sound (p := prefix5p8u181) prefix5p8u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at181p5l8a18r65432 : Cell 181 823 5 8 18 false 65432 :=
  at181p5l8batch0Ok.1

theorem at181p5l8a18r65436 : Cell 181 823 5 8 18 false 65436 :=
  at181p5l8batch0Ok.2.1

theorem at181p5l8a18r65434 : Cell 181 823 5 8 18 false 65434 :=
  at181p5l8batch0Ok.2.2.1

theorem at181p5l8a18r65433 : Cell 181 823 5 8 18 false 65433 :=
  at181p5l8batch0Ok.2.2.2.1

theorem at181p5l8a18r65427 : Cell 181 823 5 8 18 false 65427 :=
  at181p5l8batch0Ok.2.2.2.2.1

theorem at181p5l8a18r65435 : Cell 181 823 5 8 18 false 65435 :=
  at181p5l8batch0Ok.2.2.2.2.2.1

theorem at181p5l8a18r65431 : Cell 181 823 5 8 18 false 65431 :=
  at181p5l8batch0Ok.2.2.2.2.2.2.1

theorem at181p5l8m18r65430 : Cell 181 823 5 8 18 true 65430 :=
  at181p5l8batch0Ok.2.2.2.2.2.2.2.1

theorem at181p5l8m18r65438 : Cell 181 823 5 8 18 true 65438 :=
  at181p5l8batch0Ok.2.2.2.2.2.2.2.2.1

theorem at181p5l8m18r65437 : Cell 181 823 5 8 18 true 65437 :=
  at181p5l8batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at181p5l8m18r65431 : Cell 181 823 5 8 18 true 65431 :=
  at181p5l8batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at181p5l8m18r65432 : Cell 181 823 5 8 18 true 65432 :=
  (Cell.halves (i := 5) (l := 8) at181p10l9m18r65432 at181p11l9m18r65432)

theorem at181p5l8m18r65436 : Cell 181 823 5 8 18 true 65436 :=
  (Cell.halves (i := 5) (l := 8) at181p10l9m18r65436 at181p11l9m18r65436)

theorem at181p5l8m18r65434 : Cell 181 823 5 8 18 true 65434 :=
  (Cell.halves (i := 5) (l := 8) at181p10l9m18r65434 at181p11l9m18r65434)

theorem at181p5l8m18r65433 : Cell 181 823 5 8 18 true 65433 :=
  (Cell.halves (i := 5) (l := 8) at181p10l9m18r65433 at181p11l9m18r65433)

theorem at181p5l8m18r65435 : Cell 181 823 5 8 18 true 65435 :=
  (Cell.halves (i := 5) (l := 8) at181p10l9m18r65435 at181p11l9m18r65435)

end CollatzLocal.Narrow.TwinClaim
end
