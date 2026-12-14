module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAM
public import Level.Count.Anchor.TestGXPartL
public import Level.Count.Angles.PrefixDS
public import Level.Count.Angles.PrefixDT
public import Level.Count.Angles.PrefixCJ
public import Level.Count.Angles.PrefixCK
public import Level.Count.Angles.PrefixAP

/-! # The unmarked estimate at binary skip 205 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at205p10l8batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0092⟩,
   ⟨17, false, 65420, [], 0x0092⟩,
   ⟨17, false, 65426, [], 0x1089⟩,
   ⟨17, false, 65418, [], 0x0092⟩,
   ⟨17, false, 65422, [], 0x0092⟩,
   ⟨17, false, 65425, [], 0x0092⟩,
   ⟨17, false, 65417, [], 0x0092⟩,
   ⟨17, false, 65421, [], 0x0092⟩,
   ⟨17, false, 65419, [], 0x0092⟩,
   ⟨17, false, 65423, [], 0x0e91⟩,
   ⟨17, true, 65416, [], 0x0d91⟩,
   ⟨17, true, 65420, [], 0x0092⟩,
   ⟨17, true, 65426, [], 0x0092⟩,
   ⟨17, true, 65418, [], 0x0092⟩,
   ⟨17, true, 65422, [], 0x0092⟩,
   ⟨17, true, 65425, [], 0x0092⟩,
   ⟨17, true, 65417, [], 0x0e90⟩,
   ⟨17, true, 65419, [], 0x0f91⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p10l8batch0Ok : proved 205 823 10 8 at205p10l8batch0 := by
  apply History.verify_sound (p := prefix10p8u205) prefix10p8u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at205p10l8a18r65424 : Cell 205 823 10 8 18 false 65424 :=
  at205p10l8batch0Ok.1

theorem at205p10l8a18r65420 : Cell 205 823 10 8 18 false 65420 :=
  at205p10l8batch0Ok.2.1

theorem at205p10l8a18r65426 : Cell 205 823 10 8 18 false 65426 :=
  at205p10l8batch0Ok.2.2.1

theorem at205p10l8a18r65418 : Cell 205 823 10 8 18 false 65418 :=
  at205p10l8batch0Ok.2.2.2.1

theorem at205p10l8a18r65422 : Cell 205 823 10 8 18 false 65422 :=
  at205p10l8batch0Ok.2.2.2.2.1

theorem at205p10l8a18r65425 : Cell 205 823 10 8 18 false 65425 :=
  at205p10l8batch0Ok.2.2.2.2.2.1

theorem at205p10l8a18r65417 : Cell 205 823 10 8 18 false 65417 :=
  at205p10l8batch0Ok.2.2.2.2.2.2.1

theorem at205p10l8a18r65421 : Cell 205 823 10 8 18 false 65421 :=
  at205p10l8batch0Ok.2.2.2.2.2.2.2.1

theorem at205p10l8a18r65419 : Cell 205 823 10 8 18 false 65419 :=
  at205p10l8batch0Ok.2.2.2.2.2.2.2.2.1

theorem at205p10l8a18r65423 : Cell 205 823 10 8 18 false 65423 :=
  at205p10l8batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at205p10l8m18r65416 : Cell 205 823 10 8 18 true 65416 :=
  at205p10l8batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at205p10l8m18r65420 : Cell 205 823 10 8 18 true 65420 :=
  at205p10l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p10l8m18r65426 : Cell 205 823 10 8 18 true 65426 :=
  at205p10l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p10l8m18r65418 : Cell 205 823 10 8 18 true 65418 :=
  at205p10l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p10l8m18r65422 : Cell 205 823 10 8 18 true 65422 :=
  at205p10l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p10l8m18r65425 : Cell 205 823 10 8 18 true 65425 :=
  at205p10l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p10l8m18r65417 : Cell 205 823 10 8 18 true 65417 :=
  at205p10l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p10l8m18r65419 : Cell 205 823 10 8 18 true 65419 :=
  at205p10l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p10l8m18r65424 : Cell 205 823 10 8 18 true 65424 :=
  (Cell.halves (i := 10) (l := 8) at205p20l9m18r65424 at205p21l9m18r65424)

theorem at205p10l8m18r65421 : Cell 205 823 10 8 18 true 65421 :=
  (Cell.halves (i := 10) (l := 8) at205p20l9m18r65421 at205p21l9m18r65421)

theorem at205p10l8m18r65423 : Cell 205 823 10 8 18 true 65423 :=
  (Cell.halves (i := 10) (l := 8) at205p20l9m18r65423 at205p21l9m18r65423)

private def at205p44l10batch0 : List Branch :=
  [⟨17, true, 65422, [], 0x009213890000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p44l10batch0Ok : proved 205 823 44 10 at205p44l10batch0 := by
  apply History.verify_sound (p := prefix44p10u205) prefix44p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at205p44l10m18r65422 : Cell 205 823 44 10 18 true 65422 :=
  at205p44l10batch0Ok.1

private def at205p45l10batch0 : List Branch :=
  [⟨17, true, 65422, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p45l10batch0Ok : proved 205 823 45 10 at205p45l10batch0 := by
  apply History.verify_sound (p := prefix45p10u205) prefix45p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at205p45l10m18r65422 : Cell 205 823 45 10 18 true 65422 :=
  at205p45l10batch0Ok.1

private def at205p22l9batch0 : List Branch :=
  [⟨17, true, 65420, [], 0x1090⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p22l9batch0Ok : proved 205 823 22 9 at205p22l9batch0 := by
  apply History.verify_sound (p := prefix22p9u205) prefix22p9u205Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at205p22l9m18r65420 : Cell 205 823 22 9 18 true 65420 :=
  at205p22l9batch0Ok.1

theorem at205p22l9m18r65422 : Cell 205 823 22 9 18 true 65422 :=
  (Cell.halves (i := 22) (l := 9) at205p44l10m18r65422 at205p45l10m18r65422)

private def at205p23l9batch0 : List Branch :=
  [⟨17, true, 65420, [], 0x0092⟩,
   ⟨17, true, 65422, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p23l9batch0Ok : proved 205 823 23 9 at205p23l9batch0 := by
  apply History.verify_sound (p := prefix23p9u205) prefix23p9u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at205p23l9m18r65420 : Cell 205 823 23 9 18 true 65420 :=
  at205p23l9batch0Ok.1

theorem at205p23l9m18r65422 : Cell 205 823 23 9 18 true 65422 :=
  at205p23l9batch0Ok.2.1

private def at205p11l8batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0092⟩,
   ⟨17, false, 65420, [], 0x0e91⟩,
   ⟨17, false, 65426, [], 0x0f89⟩,
   ⟨17, false, 65418, [], 0x0d91⟩,
   ⟨17, false, 65422, [], 0x0e91⟩,
   ⟨17, false, 65425, [], 0x0c91⟩,
   ⟨17, false, 65417, [], 0x0092⟩,
   ⟨17, false, 65421, [], 0x0092⟩,
   ⟨17, false, 65419, [], 0x0092⟩,
   ⟨17, false, 65423, [], 0x0092⟩,
   ⟨17, true, 65424, [], 0x0092⟩,
   ⟨17, true, 65416, [], 0x0092⟩,
   ⟨17, true, 65426, [], 0x0d91⟩,
   ⟨17, true, 65418, [], 0x0f8e⟩,
   ⟨17, true, 65425, [], 0x0e8f⟩,
   ⟨17, true, 65417, [], 0x0092⟩,
   ⟨17, true, 65421, [], 0x0092⟩,
   ⟨17, true, 65419, [], 0x0092⟩,
   ⟨17, true, 65423, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p11l8batch0Ok : proved 205 823 11 8 at205p11l8batch0 := by
  apply History.verify_sound (p := prefix11p8u205) prefix11p8u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at205p11l8a18r65424 : Cell 205 823 11 8 18 false 65424 :=
  at205p11l8batch0Ok.1

theorem at205p11l8a18r65420 : Cell 205 823 11 8 18 false 65420 :=
  at205p11l8batch0Ok.2.1

theorem at205p11l8a18r65426 : Cell 205 823 11 8 18 false 65426 :=
  at205p11l8batch0Ok.2.2.1

theorem at205p11l8a18r65418 : Cell 205 823 11 8 18 false 65418 :=
  at205p11l8batch0Ok.2.2.2.1

theorem at205p11l8a18r65422 : Cell 205 823 11 8 18 false 65422 :=
  at205p11l8batch0Ok.2.2.2.2.1

theorem at205p11l8a18r65425 : Cell 205 823 11 8 18 false 65425 :=
  at205p11l8batch0Ok.2.2.2.2.2.1

theorem at205p11l8a18r65417 : Cell 205 823 11 8 18 false 65417 :=
  at205p11l8batch0Ok.2.2.2.2.2.2.1

theorem at205p11l8a18r65421 : Cell 205 823 11 8 18 false 65421 :=
  at205p11l8batch0Ok.2.2.2.2.2.2.2.1

theorem at205p11l8a18r65419 : Cell 205 823 11 8 18 false 65419 :=
  at205p11l8batch0Ok.2.2.2.2.2.2.2.2.1

theorem at205p11l8a18r65423 : Cell 205 823 11 8 18 false 65423 :=
  at205p11l8batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at205p11l8m18r65424 : Cell 205 823 11 8 18 true 65424 :=
  at205p11l8batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at205p11l8m18r65416 : Cell 205 823 11 8 18 true 65416 :=
  at205p11l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p11l8m18r65426 : Cell 205 823 11 8 18 true 65426 :=
  at205p11l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p11l8m18r65418 : Cell 205 823 11 8 18 true 65418 :=
  at205p11l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p11l8m18r65425 : Cell 205 823 11 8 18 true 65425 :=
  at205p11l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p11l8m18r65417 : Cell 205 823 11 8 18 true 65417 :=
  at205p11l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p11l8m18r65421 : Cell 205 823 11 8 18 true 65421 :=
  at205p11l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p11l8m18r65419 : Cell 205 823 11 8 18 true 65419 :=
  at205p11l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p11l8m18r65423 : Cell 205 823 11 8 18 true 65423 :=
  at205p11l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p11l8m18r65420 : Cell 205 823 11 8 18 true 65420 :=
  (Cell.halves (i := 11) (l := 8) at205p22l9m18r65420 at205p23l9m18r65420)

theorem at205p11l8m18r65422 : Cell 205 823 11 8 18 true 65422 :=
  (Cell.halves (i := 11) (l := 8) at205p22l9m18r65422 at205p23l9m18r65422)

end CollatzLocal.Narrow.TwinClaim
end
