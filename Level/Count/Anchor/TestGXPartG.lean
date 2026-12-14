module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBA
public import Level.Count.Angles.PrefixBB
public import Level.Count.Angles.PrefixAE
public import Level.Count.Angles.PrefixBR
public import Level.Count.Angles.PrefixBT
public import Level.Count.Angles.PrefixAI
public import Level.Count.Angles.PrefixJ
public import Level.Count.Angles.PrefixCH
public import Level.Count.Angles.PrefixCI
public import Level.Count.Angles.PrefixAN
public import Level.Count.Angles.PrefixBW
public import Level.Count.Angles.PrefixBY
public import Level.Count.Angles.PrefixAQ

/-! # The unmarked estimate at binary skip 205 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at205p16l10batch0 : List Branch :=
  [⟨17, true, 65420, [], 0x0092138a0000⟩,
   ⟨17, true, 65418, [], 0x0092198a0000188a0000178a0000168a0000158a0000148a0000138a0000⟩,
   ⟨17, true, 65422, [], 0x0092148a0000138a0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p16l10batch0Ok : proved 205 823 16 10 at205p16l10batch0 := by
  apply History.verify_sound (p := prefix16p10u205) prefix16p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at205p16l10m18r65420 : Cell 205 823 16 10 18 true 65420 :=
  at205p16l10batch0Ok.1

theorem at205p16l10m18r65418 : Cell 205 823 16 10 18 true 65418 :=
  at205p16l10batch0Ok.2.1

theorem at205p16l10m18r65422 : Cell 205 823 16 10 18 true 65422 :=
  at205p16l10batch0Ok.2.2.1

private def at205p17l10batch0 : List Branch :=
  [⟨17, true, 65420, [], 0x0092⟩,
   ⟨17, true, 65418, [], 0x0092⟩,
   ⟨17, true, 65422, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p17l10batch0Ok : proved 205 823 17 10 at205p17l10batch0 := by
  apply History.verify_sound (p := prefix17p10u205) prefix17p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at205p17l10m18r65420 : Cell 205 823 17 10 18 true 65420 :=
  at205p17l10batch0Ok.1

theorem at205p17l10m18r65418 : Cell 205 823 17 10 18 true 65418 :=
  at205p17l10batch0Ok.2.1

theorem at205p17l10m18r65422 : Cell 205 823 17 10 18 true 65422 :=
  at205p17l10batch0Ok.2.2.1

private def at205p8l9batch0 : List Branch :=
  [⟨17, false, 65420, [], 0x0092⟩,
   ⟨17, false, 65418, [], 0x0092⟩,
   ⟨17, false, 65422, [], 0x0092⟩,
   ⟨17, true, 65425, [], 0x0092⟩,
   ⟨17, true, 65415, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p8l9batch0Ok : proved 205 823 8 9 at205p8l9batch0 := by
  apply History.verify_sound (p := prefix8p9u205) prefix8p9u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at205p8l9a18r65420 : Cell 205 823 8 9 18 false 65420 :=
  at205p8l9batch0Ok.1

theorem at205p8l9a18r65418 : Cell 205 823 8 9 18 false 65418 :=
  at205p8l9batch0Ok.2.1

theorem at205p8l9a18r65422 : Cell 205 823 8 9 18 false 65422 :=
  at205p8l9batch0Ok.2.2.1

theorem at205p8l9m18r65425 : Cell 205 823 8 9 18 true 65425 :=
  at205p8l9batch0Ok.2.2.2.1

theorem at205p8l9m18r65415 : Cell 205 823 8 9 18 true 65415 :=
  at205p8l9batch0Ok.2.2.2.2.1

theorem at205p8l9m18r65420 : Cell 205 823 8 9 18 true 65420 :=
  (Cell.halves (i := 8) (l := 9) at205p16l10m18r65420 at205p17l10m18r65420)

theorem at205p8l9m18r65418 : Cell 205 823 8 9 18 true 65418 :=
  (Cell.halves (i := 8) (l := 9) at205p16l10m18r65418 at205p17l10m18r65418)

theorem at205p8l9m18r65422 : Cell 205 823 8 9 18 true 65422 :=
  (Cell.halves (i := 8) (l := 9) at205p16l10m18r65422 at205p17l10m18r65422)

private def at205p18l10batch0 : List Branch :=
  [⟨17, false, 65420, [], 0x0092⟩,
   ⟨17, false, 65418, [], 0x0092⟩,
   ⟨17, false, 65422, [], 0x0092⟩,
   ⟨17, true, 65425, [], 0x1190⟩,
   ⟨17, true, 65415, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p18l10batch0Ok : proved 205 823 18 10 at205p18l10batch0 := by
  apply History.verify_sound (p := prefix18p10u205) prefix18p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at205p18l10a18r65420 : Cell 205 823 18 10 18 false 65420 :=
  at205p18l10batch0Ok.1

theorem at205p18l10a18r65418 : Cell 205 823 18 10 18 false 65418 :=
  at205p18l10batch0Ok.2.1

theorem at205p18l10a18r65422 : Cell 205 823 18 10 18 false 65422 :=
  at205p18l10batch0Ok.2.2.1

theorem at205p18l10m18r65425 : Cell 205 823 18 10 18 true 65425 :=
  at205p18l10batch0Ok.2.2.2.1

theorem at205p18l10m18r65415 : Cell 205 823 18 10 18 true 65415 :=
  at205p18l10batch0Ok.2.2.2.2.1

private def at205p19l10batch0 : List Branch :=
  [⟨17, false, 65420, [], 0x0092138a0000⟩,
   ⟨17, false, 65418, [], 0x0092158a0000148a0000138a0000⟩,
   ⟨17, false, 65422, [], 0x0092148a0000138a0000⟩,
   ⟨17, true, 65425, [], 0x0092⟩,
   ⟨17, true, 65415, [], 0x0f8d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p19l10batch0Ok : proved 205 823 19 10 at205p19l10batch0 := by
  apply History.verify_sound (p := prefix19p10u205) prefix19p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at205p19l10a18r65420 : Cell 205 823 19 10 18 false 65420 :=
  at205p19l10batch0Ok.1

theorem at205p19l10a18r65418 : Cell 205 823 19 10 18 false 65418 :=
  at205p19l10batch0Ok.2.1

theorem at205p19l10a18r65422 : Cell 205 823 19 10 18 false 65422 :=
  at205p19l10batch0Ok.2.2.1

theorem at205p19l10m18r65425 : Cell 205 823 19 10 18 true 65425 :=
  at205p19l10batch0Ok.2.2.2.1

theorem at205p19l10m18r65415 : Cell 205 823 19 10 18 true 65415 :=
  at205p19l10batch0Ok.2.2.2.2.1

private def at205p9l9batch0 : List Branch :=
  [⟨17, true, 65420, [], 0x0092⟩,
   ⟨17, true, 65418, [], 0x0092⟩,
   ⟨17, true, 65422, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p9l9batch0Ok : proved 205 823 9 9 at205p9l9batch0 := by
  apply History.verify_sound (p := prefix9p9u205) prefix9p9u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at205p9l9m18r65420 : Cell 205 823 9 9 18 true 65420 :=
  at205p9l9batch0Ok.1

theorem at205p9l9m18r65418 : Cell 205 823 9 9 18 true 65418 :=
  at205p9l9batch0Ok.2.1

theorem at205p9l9m18r65422 : Cell 205 823 9 9 18 true 65422 :=
  at205p9l9batch0Ok.2.2.1

theorem at205p9l9a18r65420 : Cell 205 823 9 9 18 false 65420 :=
  (Cell.halves (i := 9) (l := 9) at205p18l10a18r65420 at205p19l10a18r65420)

theorem at205p9l9a18r65418 : Cell 205 823 9 9 18 false 65418 :=
  (Cell.halves (i := 9) (l := 9) at205p18l10a18r65418 at205p19l10a18r65418)

theorem at205p9l9a18r65422 : Cell 205 823 9 9 18 false 65422 :=
  (Cell.halves (i := 9) (l := 9) at205p18l10a18r65422 at205p19l10a18r65422)

theorem at205p9l9m18r65425 : Cell 205 823 9 9 18 true 65425 :=
  (Cell.halves (i := 9) (l := 9) at205p18l10m18r65425 at205p19l10m18r65425)

theorem at205p9l9m18r65415 : Cell 205 823 9 9 18 true 65415 :=
  (Cell.halves (i := 9) (l := 9) at205p18l10m18r65415 at205p19l10m18r65415)

private def at205p4l8batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0092⟩,
   ⟨17, false, 65416, [], 0x0092⟩,
   ⟨17, false, 65425, [], 0x1091⟩,
   ⟨17, false, 65417, [], 0x0092⟩,
   ⟨17, false, 65421, [], 0x0092⟩,
   ⟨17, false, 65419, [], 0x0092⟩,
   ⟨17, false, 65423, [], 0x0092⟩,
   ⟨17, true, 65416, [], 0x0092⟩,
   ⟨17, true, 65426, [], 0x0f91⟩,
   ⟨17, true, 65417, [], 0x0092⟩,
   ⟨17, true, 65421, [], 0x0092⟩,
   ⟨17, true, 65419, [], 0x0092⟩,
   ⟨17, true, 65423, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p4l8batch0Ok : proved 205 823 4 8 at205p4l8batch0 := by
  apply History.verify_sound (p := prefix4p8u205) prefix4p8u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at205p4l8a18r65424 : Cell 205 823 4 8 18 false 65424 :=
  at205p4l8batch0Ok.1

theorem at205p4l8a18r65416 : Cell 205 823 4 8 18 false 65416 :=
  at205p4l8batch0Ok.2.1

theorem at205p4l8a18r65425 : Cell 205 823 4 8 18 false 65425 :=
  at205p4l8batch0Ok.2.2.1

theorem at205p4l8a18r65417 : Cell 205 823 4 8 18 false 65417 :=
  at205p4l8batch0Ok.2.2.2.1

theorem at205p4l8a18r65421 : Cell 205 823 4 8 18 false 65421 :=
  at205p4l8batch0Ok.2.2.2.2.1

theorem at205p4l8a18r65419 : Cell 205 823 4 8 18 false 65419 :=
  at205p4l8batch0Ok.2.2.2.2.2.1

theorem at205p4l8a18r65423 : Cell 205 823 4 8 18 false 65423 :=
  at205p4l8batch0Ok.2.2.2.2.2.2.1

theorem at205p4l8m18r65416 : Cell 205 823 4 8 18 true 65416 :=
  at205p4l8batch0Ok.2.2.2.2.2.2.2.1

theorem at205p4l8m18r65426 : Cell 205 823 4 8 18 true 65426 :=
  at205p4l8batch0Ok.2.2.2.2.2.2.2.2.1

theorem at205p4l8m18r65417 : Cell 205 823 4 8 18 true 65417 :=
  at205p4l8batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at205p4l8m18r65421 : Cell 205 823 4 8 18 true 65421 :=
  at205p4l8batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at205p4l8m18r65419 : Cell 205 823 4 8 18 true 65419 :=
  at205p4l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p4l8m18r65423 : Cell 205 823 4 8 18 true 65423 :=
  at205p4l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p4l8a18r65420 : Cell 205 823 4 8 18 false 65420 :=
  (Cell.halves (i := 4) (l := 8) at205p8l9a18r65420 at205p9l9a18r65420)

theorem at205p4l8a18r65418 : Cell 205 823 4 8 18 false 65418 :=
  (Cell.halves (i := 4) (l := 8) at205p8l9a18r65418 at205p9l9a18r65418)

theorem at205p4l8a18r65422 : Cell 205 823 4 8 18 false 65422 :=
  (Cell.halves (i := 4) (l := 8) at205p8l9a18r65422 at205p9l9a18r65422)

theorem at205p4l8m18r65420 : Cell 205 823 4 8 18 true 65420 :=
  (Cell.halves (i := 4) (l := 8) at205p8l9m18r65420 at205p9l9m18r65420)

theorem at205p4l8m18r65418 : Cell 205 823 4 8 18 true 65418 :=
  (Cell.halves (i := 4) (l := 8) at205p8l9m18r65418 at205p9l9m18r65418)

theorem at205p4l8m18r65422 : Cell 205 823 4 8 18 true 65422 :=
  (Cell.halves (i := 4) (l := 8) at205p8l9m18r65422 at205p9l9m18r65422)

theorem at205p4l8m18r65425 : Cell 205 823 4 8 18 true 65425 :=
  (Cell.halves (i := 4) (l := 8) at205p8l9m18r65425 at205p9l9m18r65425)

theorem at205p4l8m18r65415 : Cell 205 823 4 8 18 true 65415 :=
  (Cell.halves (i := 4) (l := 8) at205p8l9m18r65415 at205p9l9m18r65415)

private def at205p20l10batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0092⟩,
   ⟨17, false, 65421, [], 0x0092⟩,
   ⟨17, false, 65419, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p20l10batch0Ok : proved 205 823 20 10 at205p20l10batch0 := by
  apply History.verify_sound (p := prefix20p10u205) prefix20p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at205p20l10a18r65424 : Cell 205 823 20 10 18 false 65424 :=
  at205p20l10batch0Ok.1

theorem at205p20l10a18r65421 : Cell 205 823 20 10 18 false 65421 :=
  at205p20l10batch0Ok.2.1

theorem at205p20l10a18r65419 : Cell 205 823 20 10 18 false 65419 :=
  at205p20l10batch0Ok.2.2.1

private def at205p21l10batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0e91⟩,
   ⟨17, false, 65421, [], 0x0092138a0000⟩,
   ⟨17, false, 65419, [], 0x0092168a0000158a0000148a0000138a0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p21l10batch0Ok : proved 205 823 21 10 at205p21l10batch0 := by
  apply History.verify_sound (p := prefix21p10u205) prefix21p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at205p21l10a18r65424 : Cell 205 823 21 10 18 false 65424 :=
  at205p21l10batch0Ok.1

theorem at205p21l10a18r65421 : Cell 205 823 21 10 18 false 65421 :=
  at205p21l10batch0Ok.2.1

theorem at205p21l10a18r65419 : Cell 205 823 21 10 18 false 65419 :=
  at205p21l10batch0Ok.2.2.1

private def at205p10l9batch0 : List Branch :=
  [⟨17, false, 65423, [], 0x0092⟩,
   ⟨17, true, 65417, [], 0x0092⟩,
   ⟨17, true, 65421, [], 0x0092⟩,
   ⟨17, true, 65419, [], 0x0092⟩,
   ⟨17, true, 65423, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p10l9batch0Ok : proved 205 823 10 9 at205p10l9batch0 := by
  apply History.verify_sound (p := prefix10p9u205) prefix10p9u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at205p10l9a18r65423 : Cell 205 823 10 9 18 false 65423 :=
  at205p10l9batch0Ok.1

theorem at205p10l9m18r65417 : Cell 205 823 10 9 18 true 65417 :=
  at205p10l9batch0Ok.2.1

theorem at205p10l9m18r65421 : Cell 205 823 10 9 18 true 65421 :=
  at205p10l9batch0Ok.2.2.1

theorem at205p10l9m18r65419 : Cell 205 823 10 9 18 true 65419 :=
  at205p10l9batch0Ok.2.2.2.1

theorem at205p10l9m18r65423 : Cell 205 823 10 9 18 true 65423 :=
  at205p10l9batch0Ok.2.2.2.2.1

theorem at205p10l9a18r65424 : Cell 205 823 10 9 18 false 65424 :=
  (Cell.halves (i := 10) (l := 9) at205p20l10a18r65424 at205p21l10a18r65424)

theorem at205p10l9a18r65421 : Cell 205 823 10 9 18 false 65421 :=
  (Cell.halves (i := 10) (l := 9) at205p20l10a18r65421 at205p21l10a18r65421)

theorem at205p10l9a18r65419 : Cell 205 823 10 9 18 false 65419 :=
  (Cell.halves (i := 10) (l := 9) at205p20l10a18r65419 at205p21l10a18r65419)

private def at205p22l10batch0 : List Branch :=
  [⟨17, false, 65423, [], 0x0092148a0000138a0000⟩,
   ⟨17, true, 65421, [], 0x0092⟩,
   ⟨17, true, 65419, [], 0x0092⟩,
   ⟨17, true, 65423, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p22l10batch0Ok : proved 205 823 22 10 at205p22l10batch0 := by
  apply History.verify_sound (p := prefix22p10u205) prefix22p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at205p22l10a18r65423 : Cell 205 823 22 10 18 false 65423 :=
  at205p22l10batch0Ok.1

theorem at205p22l10m18r65421 : Cell 205 823 22 10 18 true 65421 :=
  at205p22l10batch0Ok.2.1

theorem at205p22l10m18r65419 : Cell 205 823 22 10 18 true 65419 :=
  at205p22l10batch0Ok.2.2.1

theorem at205p22l10m18r65423 : Cell 205 823 22 10 18 true 65423 :=
  at205p22l10batch0Ok.2.2.2.1

private def at205p23l10batch0 : List Branch :=
  [⟨17, false, 65423, [], 0x0092⟩,
   ⟨17, true, 65421, [], 0x0092178a0000168a0000158a0000148a0000138a0000⟩,
   ⟨17, true, 65419, [], 0x0092138a0000⟩,
   ⟨17, true, 65423, [], 0x0092138a0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p23l10batch0Ok : proved 205 823 23 10 at205p23l10batch0 := by
  apply History.verify_sound (p := prefix23p10u205) prefix23p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at205p23l10a18r65423 : Cell 205 823 23 10 18 false 65423 :=
  at205p23l10batch0Ok.1

theorem at205p23l10m18r65421 : Cell 205 823 23 10 18 true 65421 :=
  at205p23l10batch0Ok.2.1

theorem at205p23l10m18r65419 : Cell 205 823 23 10 18 true 65419 :=
  at205p23l10batch0Ok.2.2.1

theorem at205p23l10m18r65423 : Cell 205 823 23 10 18 true 65423 :=
  at205p23l10batch0Ok.2.2.2.1

private def at205p11l9batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0092⟩,
   ⟨17, false, 65421, [], 0x0092⟩,
   ⟨17, false, 65419, [], 0x0092⟩,
   ⟨17, true, 65417, [], 0x0f91⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p11l9batch0Ok : proved 205 823 11 9 at205p11l9batch0 := by
  apply History.verify_sound (p := prefix11p9u205) prefix11p9u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at205p11l9a18r65424 : Cell 205 823 11 9 18 false 65424 :=
  at205p11l9batch0Ok.1

theorem at205p11l9a18r65421 : Cell 205 823 11 9 18 false 65421 :=
  at205p11l9batch0Ok.2.1

theorem at205p11l9a18r65419 : Cell 205 823 11 9 18 false 65419 :=
  at205p11l9batch0Ok.2.2.1

theorem at205p11l9m18r65417 : Cell 205 823 11 9 18 true 65417 :=
  at205p11l9batch0Ok.2.2.2.1

theorem at205p11l9a18r65423 : Cell 205 823 11 9 18 false 65423 :=
  (Cell.halves (i := 11) (l := 9) at205p22l10a18r65423 at205p23l10a18r65423)

theorem at205p11l9m18r65421 : Cell 205 823 11 9 18 true 65421 :=
  (Cell.halves (i := 11) (l := 9) at205p22l10m18r65421 at205p23l10m18r65421)

theorem at205p11l9m18r65419 : Cell 205 823 11 9 18 true 65419 :=
  (Cell.halves (i := 11) (l := 9) at205p22l10m18r65419 at205p23l10m18r65419)

theorem at205p11l9m18r65423 : Cell 205 823 11 9 18 true 65423 :=
  (Cell.halves (i := 11) (l := 9) at205p22l10m18r65423 at205p23l10m18r65423)

end CollatzLocal.Narrow.TwinClaim
end
