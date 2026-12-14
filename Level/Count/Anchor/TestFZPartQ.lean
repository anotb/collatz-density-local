module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAD
public import Level.Count.Angles.PrefixDX
public import Level.Count.Angles.PrefixDY
public import Level.Count.Angles.PrefixCZ
public import Level.Count.Angles.PrefixAH
public import Level.Count.Angles.PrefixCU
public import Level.Count.Angles.PrefixDJ
public import Level.Count.Angles.PrefixDG
public import Level.Count.Angles.PrefixAM
public import Level.Count.Angles.PrefixAP
public import Level.Count.Angles.PrefixN

/-! # The unmarked estimate at binary skip 181 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at181p8l8batch0 : List Branch :=
  [⟨17, false, 65435, [], 0x0d81⟩,
   ⟨17, true, 65432, [], 0x0e81⟩,
   ⟨17, true, 65434, [], 0x0e82⟩,
   ⟨17, true, 65433, [], 0x0d83⟩,
   ⟨17, true, 65435, [], 0x0d83⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p8l8batch0Ok : proved 181 823 8 8 at181p8l8batch0 := by
  apply History.verify_sound (p := prefix8p8u181) prefix8p8u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at181p8l8a18r65435 : Cell 181 823 8 8 18 false 65435 :=
  at181p8l8batch0Ok.1

theorem at181p8l8m18r65432 : Cell 181 823 8 8 18 true 65432 :=
  at181p8l8batch0Ok.2.1

theorem at181p8l8m18r65434 : Cell 181 823 8 8 18 true 65434 :=
  at181p8l8batch0Ok.2.2.1

theorem at181p8l8m18r65433 : Cell 181 823 8 8 18 true 65433 :=
  at181p8l8batch0Ok.2.2.2.1

theorem at181p8l8m18r65435 : Cell 181 823 8 8 18 true 65435 :=
  at181p8l8batch0Ok.2.2.2.2.1

private def at181p36l10batch0 : List Branch :=
  [⟨17, true, 65433, [], 0x0b84⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p36l10batch0Ok : proved 181 823 36 10 at181p36l10batch0 := by
  apply History.verify_sound (p := prefix36p10u181) prefix36p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at181p36l10m18r65433 : Cell 181 823 36 10 18 true 65433 :=
  at181p36l10batch0Ok.1

private def at181p37l10batch0 : List Branch :=
  [⟨17, true, 65433, [], 0x0b85137a0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p37l10batch0Ok : proved 181 823 37 10 at181p37l10batch0 := by
  apply History.verify_sound (p := prefix37p10u181) prefix37p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at181p37l10m18r65433 : Cell 181 823 37 10 18 true 65433 :=
  at181p37l10batch0Ok.1

private def at181p19l9batch0 : List Branch :=
  [⟨17, true, 65433, [], 0x0b84⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p19l9batch0Ok : proved 181 823 19 9 at181p19l9batch0 := by
  apply History.verify_sound (p := prefix19p9u181) prefix19p9u181Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at181p19l9m18r65433 : Cell 181 823 19 9 18 true 65433 :=
  at181p19l9batch0Ok.1

private def at181p9l8batch0 : List Branch :=
  [⟨17, false, 65435, [], 0x0c82⟩,
   ⟨17, true, 65432, [], 0x0c83⟩,
   ⟨17, true, 65434, [], 0x0c83⟩,
   ⟨17, true, 65435, [], 0x0e81⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p9l8batch0Ok : proved 181 823 9 8 at181p9l8batch0 := by
  apply History.verify_sound (p := prefix9p8u181) prefix9p8u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at181p9l8a18r65435 : Cell 181 823 9 8 18 false 65435 :=
  at181p9l8batch0Ok.1

theorem at181p9l8m18r65432 : Cell 181 823 9 8 18 true 65432 :=
  at181p9l8batch0Ok.2.1

theorem at181p9l8m18r65434 : Cell 181 823 9 8 18 true 65434 :=
  at181p9l8batch0Ok.2.2.1

theorem at181p9l8m18r65435 : Cell 181 823 9 8 18 true 65435 :=
  at181p9l8batch0Ok.2.2.2.1

theorem at181p9l8m18r65433 : Cell 181 823 9 8 18 true 65433 :=
  (Cell.halves (i := 9) (l := 8) (Cell.halves (i := 18) (l := 9) at181p36l10m18r65433 at181p37l10m18r65433) at181p19l9m18r65433)

private def at181p4l7batch0 : List Branch :=
  [⟨17, false, 65432, [], 0x0e81⟩,
   ⟨17, false, 65436, [], 0x0d82⟩,
   ⟨17, false, 65434, [], 0x0e82⟩,
   ⟨17, false, 65433, [], 0x0e82⟩,
   ⟨17, false, 65437, [], 0x0d81⟩,
   ⟨17, false, 65431, [], 0x0d82⟩,
   ⟨17, true, 65436, [], 0x0f82⟩,
   ⟨17, true, 65430, [], 0x0d82⟩,
   ⟨17, true, 65438, [], 0x0d82⟩,
   ⟨17, true, 65437, [], 0x0f81⟩,
   ⟨17, true, 65431, [], 0x0e82⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p4l7batch0Ok : proved 181 823 4 7 at181p4l7batch0 := by
  apply History.verify_sound (p := prefix4p7u181) prefix4p7u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at181p4l7a18r65432 : Cell 181 823 4 7 18 false 65432 :=
  at181p4l7batch0Ok.1

theorem at181p4l7a18r65436 : Cell 181 823 4 7 18 false 65436 :=
  at181p4l7batch0Ok.2.1

theorem at181p4l7a18r65434 : Cell 181 823 4 7 18 false 65434 :=
  at181p4l7batch0Ok.2.2.1

theorem at181p4l7a18r65433 : Cell 181 823 4 7 18 false 65433 :=
  at181p4l7batch0Ok.2.2.2.1

theorem at181p4l7a18r65437 : Cell 181 823 4 7 18 false 65437 :=
  at181p4l7batch0Ok.2.2.2.2.1

theorem at181p4l7a18r65431 : Cell 181 823 4 7 18 false 65431 :=
  at181p4l7batch0Ok.2.2.2.2.2.1

theorem at181p4l7m18r65436 : Cell 181 823 4 7 18 true 65436 :=
  at181p4l7batch0Ok.2.2.2.2.2.2.1

theorem at181p4l7m18r65430 : Cell 181 823 4 7 18 true 65430 :=
  at181p4l7batch0Ok.2.2.2.2.2.2.2.1

theorem at181p4l7m18r65438 : Cell 181 823 4 7 18 true 65438 :=
  at181p4l7batch0Ok.2.2.2.2.2.2.2.2.1

theorem at181p4l7m18r65437 : Cell 181 823 4 7 18 true 65437 :=
  at181p4l7batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at181p4l7m18r65431 : Cell 181 823 4 7 18 true 65431 :=
  at181p4l7batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at181p4l7a18r65435 : Cell 181 823 4 7 18 false 65435 :=
  (Cell.halves (i := 4) (l := 7) at181p8l8a18r65435 at181p9l8a18r65435)

theorem at181p4l7m18r65432 : Cell 181 823 4 7 18 true 65432 :=
  (Cell.halves (i := 4) (l := 7) at181p8l8m18r65432 at181p9l8m18r65432)

theorem at181p4l7m18r65434 : Cell 181 823 4 7 18 true 65434 :=
  (Cell.halves (i := 4) (l := 7) at181p8l8m18r65434 at181p9l8m18r65434)

theorem at181p4l7m18r65433 : Cell 181 823 4 7 18 true 65433 :=
  (Cell.halves (i := 4) (l := 7) at181p8l8m18r65433 at181p9l8m18r65433)

theorem at181p4l7m18r65435 : Cell 181 823 4 7 18 true 65435 :=
  (Cell.halves (i := 4) (l := 7) at181p8l8m18r65435 at181p9l8m18r65435)

private def at181p20l9batch0 : List Branch :=
  [⟨17, true, 65434, [], 0x0c83⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p20l9batch0Ok : proved 181 823 20 9 at181p20l9batch0 := by
  apply History.verify_sound (p := prefix20p9u181) prefix20p9u181Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at181p20l9m18r65434 : Cell 181 823 20 9 18 true 65434 :=
  at181p20l9batch0Ok.1

private def at181p21l9batch0 : List Branch :=
  [⟨17, true, 65434, [], 0x0e80⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p21l9batch0Ok : proved 181 823 21 9 at181p21l9batch0 := by
  apply History.verify_sound (p := prefix21p9u181) prefix21p9u181Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at181p21l9m18r65434 : Cell 181 823 21 9 18 true 65434 :=
  at181p21l9batch0Ok.1

private def at181p10l8batch0 : List Branch :=
  [⟨17, true, 65436, [], 0x0e80⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p10l8batch0Ok : proved 181 823 10 8 at181p10l8batch0 := by
  apply History.verify_sound (p := prefix10p8u181) prefix10p8u181Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at181p10l8m18r65436 : Cell 181 823 10 8 18 true 65436 :=
  at181p10l8batch0Ok.1

theorem at181p10l8m18r65434 : Cell 181 823 10 8 18 true 65434 :=
  (Cell.halves (i := 10) (l := 8) at181p20l9m18r65434 at181p21l9m18r65434)

private def at181p11l8batch0 : List Branch :=
  [⟨17, true, 65436, [], 0x0c83⟩,
   ⟨17, true, 65434, [], 0x0c83⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p11l8batch0Ok : proved 181 823 11 8 at181p11l8batch0 := by
  apply History.verify_sound (p := prefix11p8u181) prefix11p8u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at181p11l8m18r65436 : Cell 181 823 11 8 18 true 65436 :=
  at181p11l8batch0Ok.1

theorem at181p11l8m18r65434 : Cell 181 823 11 8 18 true 65434 :=
  at181p11l8batch0Ok.2.1

private def at181p5l7batch0 : List Branch :=
  [⟨17, false, 65432, [], 0x0c82⟩,
   ⟨17, false, 65436, [], 0x0c82⟩,
   ⟨17, false, 65434, [], 0x0d82⟩,
   ⟨17, false, 65433, [], 0x0c82⟩,
   ⟨17, false, 65437, [], 0x0c82⟩,
   ⟨17, false, 65435, [], 0x0c82⟩,
   ⟨17, false, 65431, [], 0x0d81⟩,
   ⟨17, true, 65432, [], 0x0d82⟩,
   ⟨17, true, 65430, [], 0x0d81⟩,
   ⟨17, true, 65438, [], 0x0e80⟩,
   ⟨17, true, 65433, [], 0x0e82⟩,
   ⟨17, true, 65437, [], 0x0d82⟩,
   ⟨17, true, 65435, [], 0x0e82⟩,
   ⟨17, true, 65431, [], 0x0d82⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p5l7batch0Ok : proved 181 823 5 7 at181p5l7batch0 := by
  apply History.verify_sound (p := prefix5p7u181) prefix5p7u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at181p5l7a18r65432 : Cell 181 823 5 7 18 false 65432 :=
  at181p5l7batch0Ok.1

theorem at181p5l7a18r65436 : Cell 181 823 5 7 18 false 65436 :=
  at181p5l7batch0Ok.2.1

theorem at181p5l7a18r65434 : Cell 181 823 5 7 18 false 65434 :=
  at181p5l7batch0Ok.2.2.1

theorem at181p5l7a18r65433 : Cell 181 823 5 7 18 false 65433 :=
  at181p5l7batch0Ok.2.2.2.1

theorem at181p5l7a18r65437 : Cell 181 823 5 7 18 false 65437 :=
  at181p5l7batch0Ok.2.2.2.2.1

theorem at181p5l7a18r65435 : Cell 181 823 5 7 18 false 65435 :=
  at181p5l7batch0Ok.2.2.2.2.2.1

theorem at181p5l7a18r65431 : Cell 181 823 5 7 18 false 65431 :=
  at181p5l7batch0Ok.2.2.2.2.2.2.1

theorem at181p5l7m18r65432 : Cell 181 823 5 7 18 true 65432 :=
  at181p5l7batch0Ok.2.2.2.2.2.2.2.1

theorem at181p5l7m18r65430 : Cell 181 823 5 7 18 true 65430 :=
  at181p5l7batch0Ok.2.2.2.2.2.2.2.2.1

theorem at181p5l7m18r65438 : Cell 181 823 5 7 18 true 65438 :=
  at181p5l7batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at181p5l7m18r65433 : Cell 181 823 5 7 18 true 65433 :=
  at181p5l7batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at181p5l7m18r65437 : Cell 181 823 5 7 18 true 65437 :=
  at181p5l7batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p5l7m18r65435 : Cell 181 823 5 7 18 true 65435 :=
  at181p5l7batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p5l7m18r65431 : Cell 181 823 5 7 18 true 65431 :=
  at181p5l7batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p5l7m18r65436 : Cell 181 823 5 7 18 true 65436 :=
  (Cell.halves (i := 5) (l := 7) at181p10l8m18r65436 at181p11l8m18r65436)

theorem at181p5l7m18r65434 : Cell 181 823 5 7 18 true 65434 :=
  (Cell.halves (i := 5) (l := 7) at181p10l8m18r65434 at181p11l8m18r65434)

end CollatzLocal.Narrow.TwinClaim
end
