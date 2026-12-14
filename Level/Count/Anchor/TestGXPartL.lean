module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixCD
public import Level.Count.Angles.PrefixCE
public import Level.Count.Angles.PrefixCG
public import Level.Count.Angles.PrefixDQ
public import Level.Count.Angles.PrefixDR
public import Level.Count.Angles.PrefixBQ
public import Level.Count.Angles.PrefixAD
public import Level.Count.Angles.PrefixDX
public import Level.Count.Angles.PrefixDY
public import Level.Count.Angles.PrefixCY
public import Level.Count.Angles.PrefixCZ
public import Level.Count.Angles.PrefixAH
public import Level.Count.Angles.PrefixDH
public import Level.Count.Angles.PrefixDI
public import Level.Count.Angles.PrefixDJ
public import Level.Count.Angles.PrefixDG

/-! # The unmarked estimate at binary skip 205 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at205p32l10batch0 : List Branch :=
  [⟨17, true, 65421, [], 0x009213890000⟩,
   ⟨17, true, 65419, [], 0x1091⟩,
   ⟨17, true, 65423, [], 0x0092158900001489000013890000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p32l10batch0Ok : proved 205 823 32 10 at205p32l10batch0 := by
  apply History.verify_sound (p := prefix32p10u205) prefix32p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at205p32l10m18r65421 : Cell 205 823 32 10 18 true 65421 :=
  at205p32l10batch0Ok.1

theorem at205p32l10m18r65419 : Cell 205 823 32 10 18 true 65419 :=
  at205p32l10batch0Ok.2.1

theorem at205p32l10m18r65423 : Cell 205 823 32 10 18 true 65423 :=
  at205p32l10batch0Ok.2.2.1

private def at205p33l10batch0 : List Branch :=
  [⟨17, true, 65421, [], 0x0092⟩,
   ⟨17, true, 65419, [], 0x0092⟩,
   ⟨17, true, 65423, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p33l10batch0Ok : proved 205 823 33 10 at205p33l10batch0 := by
  apply History.verify_sound (p := prefix33p10u205) prefix33p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at205p33l10m18r65421 : Cell 205 823 33 10 18 true 65421 :=
  at205p33l10batch0Ok.1

theorem at205p33l10m18r65419 : Cell 205 823 33 10 18 true 65419 :=
  at205p33l10batch0Ok.2.1

theorem at205p33l10m18r65423 : Cell 205 823 33 10 18 true 65423 :=
  at205p33l10batch0Ok.2.2.1

private def at205p16l9batch0 : List Branch :=
  [⟨17, true, 65424, [], 0x1191⟩,
   ⟨17, true, 65420, [], 0x0092⟩,
   ⟨17, true, 65422, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p16l9batch0Ok : proved 205 823 16 9 at205p16l9batch0 := by
  apply History.verify_sound (p := prefix16p9u205) prefix16p9u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at205p16l9m18r65424 : Cell 205 823 16 9 18 true 65424 :=
  at205p16l9batch0Ok.1

theorem at205p16l9m18r65420 : Cell 205 823 16 9 18 true 65420 :=
  at205p16l9batch0Ok.2.1

theorem at205p16l9m18r65422 : Cell 205 823 16 9 18 true 65422 :=
  at205p16l9batch0Ok.2.2.1

theorem at205p16l9m18r65421 : Cell 205 823 16 9 18 true 65421 :=
  (Cell.halves (i := 16) (l := 9) at205p32l10m18r65421 at205p33l10m18r65421)

theorem at205p16l9m18r65419 : Cell 205 823 16 9 18 true 65419 :=
  (Cell.halves (i := 16) (l := 9) at205p32l10m18r65419 at205p33l10m18r65419)

theorem at205p16l9m18r65423 : Cell 205 823 16 9 18 true 65423 :=
  (Cell.halves (i := 16) (l := 9) at205p32l10m18r65423 at205p33l10m18r65423)

private def at205p34l10batch0 : List Branch :=
  [⟨17, true, 65420, [], 0x0092⟩,
   ⟨17, true, 65422, [], 0x0092158900001489000013890000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p34l10batch0Ok : proved 205 823 34 10 at205p34l10batch0 := by
  apply History.verify_sound (p := prefix34p10u205) prefix34p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at205p34l10m18r65420 : Cell 205 823 34 10 18 true 65420 :=
  at205p34l10batch0Ok.1

theorem at205p34l10m18r65422 : Cell 205 823 34 10 18 true 65422 :=
  at205p34l10batch0Ok.2.1

private def at205p35l10batch0 : List Branch :=
  [⟨17, true, 65420, [], 0x009213890000⟩,
   ⟨17, true, 65422, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p35l10batch0Ok : proved 205 823 35 10 at205p35l10batch0 := by
  apply History.verify_sound (p := prefix35p10u205) prefix35p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at205p35l10m18r65420 : Cell 205 823 35 10 18 true 65420 :=
  at205p35l10batch0Ok.1

theorem at205p35l10m18r65422 : Cell 205 823 35 10 18 true 65422 :=
  at205p35l10batch0Ok.2.1

private def at205p17l9batch0 : List Branch :=
  [⟨17, true, 65424, [], 0x0092⟩,
   ⟨17, true, 65421, [], 0x0092⟩,
   ⟨17, true, 65419, [], 0x0092⟩,
   ⟨17, true, 65423, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p17l9batch0Ok : proved 205 823 17 9 at205p17l9batch0 := by
  apply History.verify_sound (p := prefix17p9u205) prefix17p9u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at205p17l9m18r65424 : Cell 205 823 17 9 18 true 65424 :=
  at205p17l9batch0Ok.1

theorem at205p17l9m18r65421 : Cell 205 823 17 9 18 true 65421 :=
  at205p17l9batch0Ok.2.1

theorem at205p17l9m18r65419 : Cell 205 823 17 9 18 true 65419 :=
  at205p17l9batch0Ok.2.2.1

theorem at205p17l9m18r65423 : Cell 205 823 17 9 18 true 65423 :=
  at205p17l9batch0Ok.2.2.2.1

theorem at205p17l9m18r65420 : Cell 205 823 17 9 18 true 65420 :=
  (Cell.halves (i := 17) (l := 9) at205p34l10m18r65420 at205p35l10m18r65420)

theorem at205p17l9m18r65422 : Cell 205 823 17 9 18 true 65422 :=
  (Cell.halves (i := 17) (l := 9) at205p34l10m18r65422 at205p35l10m18r65422)

private def at205p8l8batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0092⟩,
   ⟨17, false, 65420, [], 0x0092⟩,
   ⟨17, false, 65426, [], 0x0c91⟩,
   ⟨17, false, 65418, [], 0x0092⟩,
   ⟨17, false, 65422, [], 0x0092⟩,
   ⟨17, false, 65425, [], 0x0f8e⟩,
   ⟨17, false, 65417, [], 0x0092⟩,
   ⟨17, false, 65421, [], 0x0092⟩,
   ⟨17, false, 65419, [], 0x0092⟩,
   ⟨17, false, 65423, [], 0x0092⟩,
   ⟨17, true, 65416, [], 0x0e90⟩,
   ⟨17, true, 65426, [], 0x0092⟩,
   ⟨17, true, 65418, [], 0x0f91⟩,
   ⟨17, true, 65425, [], 0x0092⟩,
   ⟨17, true, 65417, [], 0x0e91⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p8l8batch0Ok : proved 205 823 8 8 at205p8l8batch0 := by
  apply History.verify_sound (p := prefix8p8u205) prefix8p8u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at205p8l8a18r65424 : Cell 205 823 8 8 18 false 65424 :=
  at205p8l8batch0Ok.1

theorem at205p8l8a18r65420 : Cell 205 823 8 8 18 false 65420 :=
  at205p8l8batch0Ok.2.1

theorem at205p8l8a18r65426 : Cell 205 823 8 8 18 false 65426 :=
  at205p8l8batch0Ok.2.2.1

theorem at205p8l8a18r65418 : Cell 205 823 8 8 18 false 65418 :=
  at205p8l8batch0Ok.2.2.2.1

theorem at205p8l8a18r65422 : Cell 205 823 8 8 18 false 65422 :=
  at205p8l8batch0Ok.2.2.2.2.1

theorem at205p8l8a18r65425 : Cell 205 823 8 8 18 false 65425 :=
  at205p8l8batch0Ok.2.2.2.2.2.1

theorem at205p8l8a18r65417 : Cell 205 823 8 8 18 false 65417 :=
  at205p8l8batch0Ok.2.2.2.2.2.2.1

theorem at205p8l8a18r65421 : Cell 205 823 8 8 18 false 65421 :=
  at205p8l8batch0Ok.2.2.2.2.2.2.2.1

theorem at205p8l8a18r65419 : Cell 205 823 8 8 18 false 65419 :=
  at205p8l8batch0Ok.2.2.2.2.2.2.2.2.1

theorem at205p8l8a18r65423 : Cell 205 823 8 8 18 false 65423 :=
  at205p8l8batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at205p8l8m18r65416 : Cell 205 823 8 8 18 true 65416 :=
  at205p8l8batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at205p8l8m18r65426 : Cell 205 823 8 8 18 true 65426 :=
  at205p8l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p8l8m18r65418 : Cell 205 823 8 8 18 true 65418 :=
  at205p8l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p8l8m18r65425 : Cell 205 823 8 8 18 true 65425 :=
  at205p8l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p8l8m18r65417 : Cell 205 823 8 8 18 true 65417 :=
  at205p8l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p8l8m18r65424 : Cell 205 823 8 8 18 true 65424 :=
  (Cell.halves (i := 8) (l := 8) at205p16l9m18r65424 at205p17l9m18r65424)

theorem at205p8l8m18r65420 : Cell 205 823 8 8 18 true 65420 :=
  (Cell.halves (i := 8) (l := 8) at205p16l9m18r65420 at205p17l9m18r65420)

theorem at205p8l8m18r65422 : Cell 205 823 8 8 18 true 65422 :=
  (Cell.halves (i := 8) (l := 8) at205p16l9m18r65422 at205p17l9m18r65422)

theorem at205p8l8m18r65421 : Cell 205 823 8 8 18 true 65421 :=
  (Cell.halves (i := 8) (l := 8) at205p16l9m18r65421 at205p17l9m18r65421)

theorem at205p8l8m18r65419 : Cell 205 823 8 8 18 true 65419 :=
  (Cell.halves (i := 8) (l := 8) at205p16l9m18r65419 at205p17l9m18r65419)

theorem at205p8l8m18r65423 : Cell 205 823 8 8 18 true 65423 :=
  (Cell.halves (i := 8) (l := 8) at205p16l9m18r65423 at205p17l9m18r65423)

private def at205p36l10batch0 : List Branch :=
  [⟨17, false, 65420, [], 0x0092⟩,
   ⟨17, false, 65422, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p36l10batch0Ok : proved 205 823 36 10 at205p36l10batch0 := by
  apply History.verify_sound (p := prefix36p10u205) prefix36p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at205p36l10a18r65420 : Cell 205 823 36 10 18 false 65420 :=
  at205p36l10batch0Ok.1

theorem at205p36l10a18r65422 : Cell 205 823 36 10 18 false 65422 :=
  at205p36l10batch0Ok.2.1

private def at205p37l10batch0 : List Branch :=
  [⟨17, false, 65420, [], 0x0f90⟩,
   ⟨17, false, 65422, [], 0x0092158900001489000013890000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p37l10batch0Ok : proved 205 823 37 10 at205p37l10batch0 := by
  apply History.verify_sound (p := prefix37p10u205) prefix37p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at205p37l10a18r65420 : Cell 205 823 37 10 18 false 65420 :=
  at205p37l10batch0Ok.1

theorem at205p37l10a18r65422 : Cell 205 823 37 10 18 false 65422 :=
  at205p37l10batch0Ok.2.1

private def at205p18l9batch0 : List Branch :=
  [⟨17, false, 65421, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p18l9batch0Ok : proved 205 823 18 9 at205p18l9batch0 := by
  apply History.verify_sound (p := prefix18p9u205) prefix18p9u205Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at205p18l9a18r65421 : Cell 205 823 18 9 18 false 65421 :=
  at205p18l9batch0Ok.1

theorem at205p18l9a18r65420 : Cell 205 823 18 9 18 false 65420 :=
  (Cell.halves (i := 18) (l := 9) at205p36l10a18r65420 at205p37l10a18r65420)

theorem at205p18l9a18r65422 : Cell 205 823 18 9 18 false 65422 :=
  (Cell.halves (i := 18) (l := 9) at205p36l10a18r65422 at205p37l10a18r65422)

private def at205p19l9batch0 : List Branch :=
  [⟨17, false, 65420, [], 0x0092⟩,
   ⟨17, false, 65422, [], 0x0092⟩,
   ⟨17, false, 65421, [], 0x0e91⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p19l9batch0Ok : proved 205 823 19 9 at205p19l9batch0 := by
  apply History.verify_sound (p := prefix19p9u205) prefix19p9u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at205p19l9a18r65420 : Cell 205 823 19 9 18 false 65420 :=
  at205p19l9batch0Ok.1

theorem at205p19l9a18r65422 : Cell 205 823 19 9 18 false 65422 :=
  at205p19l9batch0Ok.2.1

theorem at205p19l9a18r65421 : Cell 205 823 19 9 18 false 65421 :=
  at205p19l9batch0Ok.2.2.1

private def at205p9l8batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0e90⟩,
   ⟨17, false, 65426, [], 0x0092⟩,
   ⟨17, false, 65418, [], 0x0f8f⟩,
   ⟨17, false, 65425, [], 0x0092⟩,
   ⟨17, false, 65417, [], 0x0e90⟩,
   ⟨17, false, 65419, [], 0x0e91⟩,
   ⟨17, false, 65423, [], 0x0092⟩,
   ⟨17, true, 65424, [], 0x0092⟩,
   ⟨17, true, 65416, [], 0x0092⟩,
   ⟨17, true, 65420, [], 0x0092⟩,
   ⟨17, true, 65426, [], 0x0d91⟩,
   ⟨17, true, 65418, [], 0x0092⟩,
   ⟨17, true, 65422, [], 0x0092⟩,
   ⟨17, true, 65425, [], 0x0e91⟩,
   ⟨17, true, 65417, [], 0x0092⟩,
   ⟨17, true, 65421, [], 0x0092⟩,
   ⟨17, true, 65419, [], 0x0092⟩,
   ⟨17, true, 65423, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p9l8batch0Ok : proved 205 823 9 8 at205p9l8batch0 := by
  apply History.verify_sound (p := prefix9p8u205) prefix9p8u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at205p9l8a18r65424 : Cell 205 823 9 8 18 false 65424 :=
  at205p9l8batch0Ok.1

theorem at205p9l8a18r65426 : Cell 205 823 9 8 18 false 65426 :=
  at205p9l8batch0Ok.2.1

theorem at205p9l8a18r65418 : Cell 205 823 9 8 18 false 65418 :=
  at205p9l8batch0Ok.2.2.1

theorem at205p9l8a18r65425 : Cell 205 823 9 8 18 false 65425 :=
  at205p9l8batch0Ok.2.2.2.1

theorem at205p9l8a18r65417 : Cell 205 823 9 8 18 false 65417 :=
  at205p9l8batch0Ok.2.2.2.2.1

theorem at205p9l8a18r65419 : Cell 205 823 9 8 18 false 65419 :=
  at205p9l8batch0Ok.2.2.2.2.2.1

theorem at205p9l8a18r65423 : Cell 205 823 9 8 18 false 65423 :=
  at205p9l8batch0Ok.2.2.2.2.2.2.1

theorem at205p9l8m18r65424 : Cell 205 823 9 8 18 true 65424 :=
  at205p9l8batch0Ok.2.2.2.2.2.2.2.1

theorem at205p9l8m18r65416 : Cell 205 823 9 8 18 true 65416 :=
  at205p9l8batch0Ok.2.2.2.2.2.2.2.2.1

theorem at205p9l8m18r65420 : Cell 205 823 9 8 18 true 65420 :=
  at205p9l8batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at205p9l8m18r65426 : Cell 205 823 9 8 18 true 65426 :=
  at205p9l8batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at205p9l8m18r65418 : Cell 205 823 9 8 18 true 65418 :=
  at205p9l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p9l8m18r65422 : Cell 205 823 9 8 18 true 65422 :=
  at205p9l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p9l8m18r65425 : Cell 205 823 9 8 18 true 65425 :=
  at205p9l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p9l8m18r65417 : Cell 205 823 9 8 18 true 65417 :=
  at205p9l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p9l8m18r65421 : Cell 205 823 9 8 18 true 65421 :=
  at205p9l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p9l8m18r65419 : Cell 205 823 9 8 18 true 65419 :=
  at205p9l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p9l8m18r65423 : Cell 205 823 9 8 18 true 65423 :=
  at205p9l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p9l8a18r65420 : Cell 205 823 9 8 18 false 65420 :=
  (Cell.halves (i := 9) (l := 8) at205p18l9a18r65420 at205p19l9a18r65420)

theorem at205p9l8a18r65422 : Cell 205 823 9 8 18 false 65422 :=
  (Cell.halves (i := 9) (l := 8) at205p18l9a18r65422 at205p19l9a18r65422)

theorem at205p9l8a18r65421 : Cell 205 823 9 8 18 false 65421 :=
  (Cell.halves (i := 9) (l := 8) at205p18l9a18r65421 at205p19l9a18r65421)

private def at205p40l10batch0 : List Branch :=
  [⟨17, true, 65421, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p40l10batch0Ok : proved 205 823 40 10 at205p40l10batch0 := by
  apply History.verify_sound (p := prefix40p10u205) prefix40p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at205p40l10m18r65421 : Cell 205 823 40 10 18 true 65421 :=
  at205p40l10batch0Ok.1

private def at205p41l10batch0 : List Branch :=
  [⟨17, true, 65421, [], 0x0f91⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p41l10batch0Ok : proved 205 823 41 10 at205p41l10batch0 := by
  apply History.verify_sound (p := prefix41p10u205) prefix41p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at205p41l10m18r65421 : Cell 205 823 41 10 18 true 65421 :=
  at205p41l10batch0Ok.1

private def at205p20l9batch0 : List Branch :=
  [⟨17, true, 65424, [], 0x0092⟩,
   ⟨17, true, 65423, [], 0x1191⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p20l9batch0Ok : proved 205 823 20 9 at205p20l9batch0 := by
  apply History.verify_sound (p := prefix20p9u205) prefix20p9u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at205p20l9m18r65424 : Cell 205 823 20 9 18 true 65424 :=
  at205p20l9batch0Ok.1

theorem at205p20l9m18r65423 : Cell 205 823 20 9 18 true 65423 :=
  at205p20l9batch0Ok.2.1

theorem at205p20l9m18r65421 : Cell 205 823 20 9 18 true 65421 :=
  (Cell.halves (i := 20) (l := 9) at205p40l10m18r65421 at205p41l10m18r65421)

private def at205p21l9batch0 : List Branch :=
  [⟨17, true, 65424, [], 0x0e90⟩,
   ⟨17, true, 65421, [], 0x0092⟩,
   ⟨17, true, 65423, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p21l9batch0Ok : proved 205 823 21 9 at205p21l9batch0 := by
  apply History.verify_sound (p := prefix21p9u205) prefix21p9u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at205p21l9m18r65424 : Cell 205 823 21 9 18 true 65424 :=
  at205p21l9batch0Ok.1

theorem at205p21l9m18r65421 : Cell 205 823 21 9 18 true 65421 :=
  at205p21l9batch0Ok.2.1

theorem at205p21l9m18r65423 : Cell 205 823 21 9 18 true 65423 :=
  at205p21l9batch0Ok.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
