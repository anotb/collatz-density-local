module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAF
public import Level.Count.Angles.PrefixAJ
public import Level.Count.Angles.PrefixK
public import Level.Count.Angles.PrefixBG
public import Level.Count.Angles.PrefixAR
public import Level.Count.Angles.PrefixP
public import Level.Count.Angles.PrefixCS
public import Level.Count.Angles.PrefixBI
public import Level.Count.Angles.PrefixBK
public import Level.Count.Angles.PrefixU
public import Level.Count.Angles.PrefixBL
public import Level.Count.Angles.PrefixBN
public import Level.Count.Angles.PrefixZ

/-! # The unmarked estimate at binary skip 205 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at205p8l10batch0 : List Branch :=
  [⟨17, false, 65425, [], 0x1190⟩,
   ⟨17, true, 65425, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p8l10batch0Ok : proved 205 823 8 10 at205p8l10batch0 := by
  apply History.verify_sound (p := prefix8p10u205) prefix8p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at205p8l10a18r65425 : Cell 205 823 8 10 18 false 65425 :=
  at205p8l10batch0Ok.1

theorem at205p8l10m18r65425 : Cell 205 823 8 10 18 true 65425 :=
  at205p8l10batch0Ok.2.1

private def at205p9l10batch0 : List Branch :=
  [⟨17, false, 65425, [], 0x0092⟩,
   ⟨17, true, 65425, [], 0x0092138a0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p9l10batch0Ok : proved 205 823 9 10 at205p9l10batch0 := by
  apply History.verify_sound (p := prefix9p10u205) prefix9p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at205p9l10a18r65425 : Cell 205 823 9 10 18 false 65425 :=
  at205p9l10batch0Ok.1

theorem at205p9l10m18r65425 : Cell 205 823 9 10 18 true 65425 :=
  at205p9l10batch0Ok.2.1

private def at205p4l9batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0092⟩,
   ⟨17, false, 65420, [], 0x0092⟩,
   ⟨17, false, 65418, [], 0x0092⟩,
   ⟨17, false, 65422, [], 0x0092⟩,
   ⟨17, true, 65415, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p4l9batch0Ok : proved 205 823 4 9 at205p4l9batch0 := by
  apply History.verify_sound (p := prefix4p9u205) prefix4p9u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at205p4l9a18r65424 : Cell 205 823 4 9 18 false 65424 :=
  at205p4l9batch0Ok.1

theorem at205p4l9a18r65420 : Cell 205 823 4 9 18 false 65420 :=
  at205p4l9batch0Ok.2.1

theorem at205p4l9a18r65418 : Cell 205 823 4 9 18 false 65418 :=
  at205p4l9batch0Ok.2.2.1

theorem at205p4l9a18r65422 : Cell 205 823 4 9 18 false 65422 :=
  at205p4l9batch0Ok.2.2.2.1

theorem at205p4l9m18r65415 : Cell 205 823 4 9 18 true 65415 :=
  at205p4l9batch0Ok.2.2.2.2.1

theorem at205p4l9a18r65425 : Cell 205 823 4 9 18 false 65425 :=
  (Cell.halves (i := 4) (l := 9) at205p8l10a18r65425 at205p9l10a18r65425)

theorem at205p4l9m18r65425 : Cell 205 823 4 9 18 true 65425 :=
  (Cell.halves (i := 4) (l := 9) at205p8l10m18r65425 at205p9l10m18r65425)

private def at205p10l10batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0092⟩,
   ⟨17, false, 65420, [], 0x0092148a0000138a0000⟩,
   ⟨17, false, 65418, [], 0x0092138a0000⟩,
   ⟨17, false, 65422, [], 0x0092138a0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p10l10batch0Ok : proved 205 823 10 10 at205p10l10batch0 := by
  apply History.verify_sound (p := prefix10p10u205) prefix10p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at205p10l10a18r65424 : Cell 205 823 10 10 18 false 65424 :=
  at205p10l10batch0Ok.1

theorem at205p10l10a18r65420 : Cell 205 823 10 10 18 false 65420 :=
  at205p10l10batch0Ok.2.1

theorem at205p10l10a18r65418 : Cell 205 823 10 10 18 false 65418 :=
  at205p10l10batch0Ok.2.2.1

theorem at205p10l10a18r65422 : Cell 205 823 10 10 18 false 65422 :=
  at205p10l10batch0Ok.2.2.2.1

private def at205p11l10batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0092168a0000158a0000148a0000138a0000⟩,
   ⟨17, false, 65420, [], 0x0092⟩,
   ⟨17, false, 65418, [], 0x0092⟩,
   ⟨17, false, 65422, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p11l10batch0Ok : proved 205 823 11 10 at205p11l10batch0 := by
  apply History.verify_sound (p := prefix11p10u205) prefix11p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at205p11l10a18r65424 : Cell 205 823 11 10 18 false 65424 :=
  at205p11l10batch0Ok.1

theorem at205p11l10a18r65420 : Cell 205 823 11 10 18 false 65420 :=
  at205p11l10batch0Ok.2.1

theorem at205p11l10a18r65418 : Cell 205 823 11 10 18 false 65418 :=
  at205p11l10batch0Ok.2.2.1

theorem at205p11l10a18r65422 : Cell 205 823 11 10 18 false 65422 :=
  at205p11l10batch0Ok.2.2.2.1

private def at205p5l9batch0 : List Branch :=
  [⟨17, false, 65425, [], 0x0092⟩,
   ⟨17, true, 65425, [], 0x0092⟩,
   ⟨17, true, 65415, [], 0x0f91⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p5l9batch0Ok : proved 205 823 5 9 at205p5l9batch0 := by
  apply History.verify_sound (p := prefix5p9u205) prefix5p9u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at205p5l9a18r65425 : Cell 205 823 5 9 18 false 65425 :=
  at205p5l9batch0Ok.1

theorem at205p5l9m18r65425 : Cell 205 823 5 9 18 true 65425 :=
  at205p5l9batch0Ok.2.1

theorem at205p5l9m18r65415 : Cell 205 823 5 9 18 true 65415 :=
  at205p5l9batch0Ok.2.2.1

theorem at205p5l9a18r65424 : Cell 205 823 5 9 18 false 65424 :=
  (Cell.halves (i := 5) (l := 9) at205p10l10a18r65424 at205p11l10a18r65424)

theorem at205p5l9a18r65420 : Cell 205 823 5 9 18 false 65420 :=
  (Cell.halves (i := 5) (l := 9) at205p10l10a18r65420 at205p11l10a18r65420)

theorem at205p5l9a18r65418 : Cell 205 823 5 9 18 false 65418 :=
  (Cell.halves (i := 5) (l := 9) at205p10l10a18r65418 at205p11l10a18r65418)

theorem at205p5l9a18r65422 : Cell 205 823 5 9 18 false 65422 :=
  (Cell.halves (i := 5) (l := 9) at205p10l10a18r65422 at205p11l10a18r65422)

private def at205p2l8batch0 : List Branch :=
  [⟨17, false, 65416, [], 0x0092⟩,
   ⟨17, false, 65414, [], 0x0e91⟩,
   ⟨17, false, 65417, [], 0x0092⟩,
   ⟨17, false, 65421, [], 0x0092⟩,
   ⟨17, false, 65419, [], 0x0092⟩,
   ⟨17, false, 65423, [], 0x0092⟩,
   ⟨17, true, 65424, [], 0x0092⟩,
   ⟨17, true, 65416, [], 0x0092⟩,
   ⟨17, true, 65426, [], 0x1191⟩,
   ⟨17, true, 65414, [], 0x0092⟩,
   ⟨17, true, 65417, [], 0x0092⟩,
   ⟨17, true, 65421, [], 0x0092⟩,
   ⟨17, true, 65419, [], 0x0092⟩,
   ⟨17, true, 65423, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p2l8batch0Ok : proved 205 823 2 8 at205p2l8batch0 := by
  apply History.verify_sound (p := prefix2p8u205) prefix2p8u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at205p2l8a18r65416 : Cell 205 823 2 8 18 false 65416 :=
  at205p2l8batch0Ok.1

theorem at205p2l8a18r65414 : Cell 205 823 2 8 18 false 65414 :=
  at205p2l8batch0Ok.2.1

theorem at205p2l8a18r65417 : Cell 205 823 2 8 18 false 65417 :=
  at205p2l8batch0Ok.2.2.1

theorem at205p2l8a18r65421 : Cell 205 823 2 8 18 false 65421 :=
  at205p2l8batch0Ok.2.2.2.1

theorem at205p2l8a18r65419 : Cell 205 823 2 8 18 false 65419 :=
  at205p2l8batch0Ok.2.2.2.2.1

theorem at205p2l8a18r65423 : Cell 205 823 2 8 18 false 65423 :=
  at205p2l8batch0Ok.2.2.2.2.2.1

theorem at205p2l8m18r65424 : Cell 205 823 2 8 18 true 65424 :=
  at205p2l8batch0Ok.2.2.2.2.2.2.1

theorem at205p2l8m18r65416 : Cell 205 823 2 8 18 true 65416 :=
  at205p2l8batch0Ok.2.2.2.2.2.2.2.1

theorem at205p2l8m18r65426 : Cell 205 823 2 8 18 true 65426 :=
  at205p2l8batch0Ok.2.2.2.2.2.2.2.2.1

theorem at205p2l8m18r65414 : Cell 205 823 2 8 18 true 65414 :=
  at205p2l8batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at205p2l8m18r65417 : Cell 205 823 2 8 18 true 65417 :=
  at205p2l8batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at205p2l8m18r65421 : Cell 205 823 2 8 18 true 65421 :=
  at205p2l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p2l8m18r65419 : Cell 205 823 2 8 18 true 65419 :=
  at205p2l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p2l8m18r65423 : Cell 205 823 2 8 18 true 65423 :=
  at205p2l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p2l8a18r65424 : Cell 205 823 2 8 18 false 65424 :=
  (Cell.halves (i := 2) (l := 8) at205p4l9a18r65424 at205p5l9a18r65424)

theorem at205p2l8a18r65420 : Cell 205 823 2 8 18 false 65420 :=
  (Cell.halves (i := 2) (l := 8) at205p4l9a18r65420 at205p5l9a18r65420)

theorem at205p2l8a18r65418 : Cell 205 823 2 8 18 false 65418 :=
  (Cell.halves (i := 2) (l := 8) at205p4l9a18r65418 at205p5l9a18r65418)

theorem at205p2l8a18r65422 : Cell 205 823 2 8 18 false 65422 :=
  (Cell.halves (i := 2) (l := 8) at205p4l9a18r65422 at205p5l9a18r65422)

theorem at205p2l8a18r65425 : Cell 205 823 2 8 18 false 65425 :=
  (Cell.halves (i := 2) (l := 8) at205p4l9a18r65425 at205p5l9a18r65425)

theorem at205p2l8m18r65425 : Cell 205 823 2 8 18 true 65425 :=
  (Cell.halves (i := 2) (l := 8) at205p4l9m18r65425 at205p5l9m18r65425)

theorem at205p2l8m18r65415 : Cell 205 823 2 8 18 true 65415 :=
  (Cell.halves (i := 2) (l := 8) at205p4l9m18r65415 at205p5l9m18r65415)

private def at205p12l10batch0 : List Branch :=
  [⟨17, false, 65417, [], 0x0092148a0000138a0000⟩,
   ⟨17, false, 65421, [], 0x0092158a0000148a0000138a0000⟩,
   ⟨17, false, 65419, [], 0x0092138a0000⟩,
   ⟨17, false, 65423, [], 0x0092⟩,
   ⟨17, true, 65416, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p12l10batch0Ok : proved 205 823 12 10 at205p12l10batch0 := by
  apply History.verify_sound (p := prefix12p10u205) prefix12p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at205p12l10a18r65417 : Cell 205 823 12 10 18 false 65417 :=
  at205p12l10batch0Ok.1

theorem at205p12l10a18r65421 : Cell 205 823 12 10 18 false 65421 :=
  at205p12l10batch0Ok.2.1

theorem at205p12l10a18r65419 : Cell 205 823 12 10 18 false 65419 :=
  at205p12l10batch0Ok.2.2.1

theorem at205p12l10a18r65423 : Cell 205 823 12 10 18 false 65423 :=
  at205p12l10batch0Ok.2.2.2.1

theorem at205p12l10m18r65416 : Cell 205 823 12 10 18 true 65416 :=
  at205p12l10batch0Ok.2.2.2.2.1

private def at205p13l10batch0 : List Branch :=
  [⟨17, false, 65417, [], 0x0092⟩,
   ⟨17, false, 65421, [], 0x0092⟩,
   ⟨17, false, 65419, [], 0x0092⟩,
   ⟨17, false, 65423, [], 0x0092138a0000⟩,
   ⟨17, true, 65416, [], 0x0f91⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p13l10batch0Ok : proved 205 823 13 10 at205p13l10batch0 := by
  apply History.verify_sound (p := prefix13p10u205) prefix13p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at205p13l10a18r65417 : Cell 205 823 13 10 18 false 65417 :=
  at205p13l10batch0Ok.1

theorem at205p13l10a18r65421 : Cell 205 823 13 10 18 false 65421 :=
  at205p13l10batch0Ok.2.1

theorem at205p13l10a18r65419 : Cell 205 823 13 10 18 false 65419 :=
  at205p13l10batch0Ok.2.2.1

theorem at205p13l10a18r65423 : Cell 205 823 13 10 18 false 65423 :=
  at205p13l10batch0Ok.2.2.2.1

theorem at205p13l10m18r65416 : Cell 205 823 13 10 18 true 65416 :=
  at205p13l10batch0Ok.2.2.2.2.1

private def at205p6l9batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0092⟩,
   ⟨17, false, 65416, [], 0x0f91⟩,
   ⟨17, false, 65420, [], 0x0092⟩,
   ⟨17, false, 65418, [], 0x0092⟩,
   ⟨17, false, 65414, [], 0x0092⟩,
   ⟨17, false, 65422, [], 0x0092⟩,
   ⟨17, false, 65425, [], 0x0092⟩,
   ⟨17, true, 65424, [], 0x0092⟩,
   ⟨17, true, 65426, [], 0x0092⟩,
   ⟨17, true, 65414, [], 0x0092⟩,
   ⟨17, true, 65425, [], 0x0092⟩,
   ⟨17, true, 65417, [], 0x0092⟩,
   ⟨17, true, 65421, [], 0x0092⟩,
   ⟨17, true, 65419, [], 0x0092⟩,
   ⟨17, true, 65415, [], 0x0092⟩,
   ⟨17, true, 65423, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p6l9batch0Ok : proved 205 823 6 9 at205p6l9batch0 := by
  apply History.verify_sound (p := prefix6p9u205) prefix6p9u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at205p6l9a18r65424 : Cell 205 823 6 9 18 false 65424 :=
  at205p6l9batch0Ok.1

theorem at205p6l9a18r65416 : Cell 205 823 6 9 18 false 65416 :=
  at205p6l9batch0Ok.2.1

theorem at205p6l9a18r65420 : Cell 205 823 6 9 18 false 65420 :=
  at205p6l9batch0Ok.2.2.1

theorem at205p6l9a18r65418 : Cell 205 823 6 9 18 false 65418 :=
  at205p6l9batch0Ok.2.2.2.1

theorem at205p6l9a18r65414 : Cell 205 823 6 9 18 false 65414 :=
  at205p6l9batch0Ok.2.2.2.2.1

theorem at205p6l9a18r65422 : Cell 205 823 6 9 18 false 65422 :=
  at205p6l9batch0Ok.2.2.2.2.2.1

theorem at205p6l9a18r65425 : Cell 205 823 6 9 18 false 65425 :=
  at205p6l9batch0Ok.2.2.2.2.2.2.1

theorem at205p6l9m18r65424 : Cell 205 823 6 9 18 true 65424 :=
  at205p6l9batch0Ok.2.2.2.2.2.2.2.1

theorem at205p6l9m18r65426 : Cell 205 823 6 9 18 true 65426 :=
  at205p6l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at205p6l9m18r65414 : Cell 205 823 6 9 18 true 65414 :=
  at205p6l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at205p6l9m18r65425 : Cell 205 823 6 9 18 true 65425 :=
  at205p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at205p6l9m18r65417 : Cell 205 823 6 9 18 true 65417 :=
  at205p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p6l9m18r65421 : Cell 205 823 6 9 18 true 65421 :=
  at205p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p6l9m18r65419 : Cell 205 823 6 9 18 true 65419 :=
  at205p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p6l9m18r65415 : Cell 205 823 6 9 18 true 65415 :=
  at205p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p6l9m18r65423 : Cell 205 823 6 9 18 true 65423 :=
  at205p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p6l9a18r65417 : Cell 205 823 6 9 18 false 65417 :=
  (Cell.halves (i := 6) (l := 9) at205p12l10a18r65417 at205p13l10a18r65417)

theorem at205p6l9a18r65421 : Cell 205 823 6 9 18 false 65421 :=
  (Cell.halves (i := 6) (l := 9) at205p12l10a18r65421 at205p13l10a18r65421)

theorem at205p6l9a18r65419 : Cell 205 823 6 9 18 false 65419 :=
  (Cell.halves (i := 6) (l := 9) at205p12l10a18r65419 at205p13l10a18r65419)

theorem at205p6l9a18r65423 : Cell 205 823 6 9 18 false 65423 :=
  (Cell.halves (i := 6) (l := 9) at205p12l10a18r65423 at205p13l10a18r65423)

theorem at205p6l9m18r65416 : Cell 205 823 6 9 18 true 65416 :=
  (Cell.halves (i := 6) (l := 9) at205p12l10m18r65416 at205p13l10m18r65416)

private def at205p14l10batch0 : List Branch :=
  [⟨17, true, 65424, [], 0x0092⟩,
   ⟨17, true, 65417, [], 0x0092138a0000⟩,
   ⟨17, true, 65421, [], 0x0092138a0000⟩,
   ⟨17, true, 65419, [], 0x0092158a0000148a0000138a0000⟩,
   ⟨17, true, 65423, [], 0x0092148a0000138a0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p14l10batch0Ok : proved 205 823 14 10 at205p14l10batch0 := by
  apply History.verify_sound (p := prefix14p10u205) prefix14p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at205p14l10m18r65424 : Cell 205 823 14 10 18 true 65424 :=
  at205p14l10batch0Ok.1

theorem at205p14l10m18r65417 : Cell 205 823 14 10 18 true 65417 :=
  at205p14l10batch0Ok.2.1

theorem at205p14l10m18r65421 : Cell 205 823 14 10 18 true 65421 :=
  at205p14l10batch0Ok.2.2.1

theorem at205p14l10m18r65419 : Cell 205 823 14 10 18 true 65419 :=
  at205p14l10batch0Ok.2.2.2.1

theorem at205p14l10m18r65423 : Cell 205 823 14 10 18 true 65423 :=
  at205p14l10batch0Ok.2.2.2.2.1

private def at205p15l10batch0 : List Branch :=
  [⟨17, true, 65424, [], 0x0092138a0000⟩,
   ⟨17, true, 65417, [], 0x0092⟩,
   ⟨17, true, 65421, [], 0x0092⟩,
   ⟨17, true, 65419, [], 0x0092⟩,
   ⟨17, true, 65423, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p15l10batch0Ok : proved 205 823 15 10 at205p15l10batch0 := by
  apply History.verify_sound (p := prefix15p10u205) prefix15p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at205p15l10m18r65424 : Cell 205 823 15 10 18 true 65424 :=
  at205p15l10batch0Ok.1

theorem at205p15l10m18r65417 : Cell 205 823 15 10 18 true 65417 :=
  at205p15l10batch0Ok.2.1

theorem at205p15l10m18r65421 : Cell 205 823 15 10 18 true 65421 :=
  at205p15l10batch0Ok.2.2.1

theorem at205p15l10m18r65419 : Cell 205 823 15 10 18 true 65419 :=
  at205p15l10batch0Ok.2.2.2.1

theorem at205p15l10m18r65423 : Cell 205 823 15 10 18 true 65423 :=
  at205p15l10batch0Ok.2.2.2.2.1

private def at205p7l9batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0092⟩,
   ⟨17, false, 65416, [], 0x0092⟩,
   ⟨17, false, 65420, [], 0x0092⟩,
   ⟨17, false, 65418, [], 0x0092⟩,
   ⟨17, false, 65414, [], 0x0092⟩,
   ⟨17, false, 65422, [], 0x0092⟩,
   ⟨17, false, 65425, [], 0x0092⟩,
   ⟨17, false, 65417, [], 0x0092⟩,
   ⟨17, false, 65421, [], 0x0092⟩,
   ⟨17, false, 65419, [], 0x0092⟩,
   ⟨17, false, 65423, [], 0x0092⟩,
   ⟨17, true, 65416, [], 0x0092⟩,
   ⟨17, true, 65426, [], 0x0092⟩,
   ⟨17, true, 65414, [], 0x0e91⟩,
   ⟨17, true, 65425, [], 0x0092⟩,
   ⟨17, true, 65415, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p7l9batch0Ok : proved 205 823 7 9 at205p7l9batch0 := by
  apply History.verify_sound (p := prefix7p9u205) prefix7p9u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at205p7l9a18r65424 : Cell 205 823 7 9 18 false 65424 :=
  at205p7l9batch0Ok.1

theorem at205p7l9a18r65416 : Cell 205 823 7 9 18 false 65416 :=
  at205p7l9batch0Ok.2.1

theorem at205p7l9a18r65420 : Cell 205 823 7 9 18 false 65420 :=
  at205p7l9batch0Ok.2.2.1

theorem at205p7l9a18r65418 : Cell 205 823 7 9 18 false 65418 :=
  at205p7l9batch0Ok.2.2.2.1

theorem at205p7l9a18r65414 : Cell 205 823 7 9 18 false 65414 :=
  at205p7l9batch0Ok.2.2.2.2.1

theorem at205p7l9a18r65422 : Cell 205 823 7 9 18 false 65422 :=
  at205p7l9batch0Ok.2.2.2.2.2.1

theorem at205p7l9a18r65425 : Cell 205 823 7 9 18 false 65425 :=
  at205p7l9batch0Ok.2.2.2.2.2.2.1

theorem at205p7l9a18r65417 : Cell 205 823 7 9 18 false 65417 :=
  at205p7l9batch0Ok.2.2.2.2.2.2.2.1

theorem at205p7l9a18r65421 : Cell 205 823 7 9 18 false 65421 :=
  at205p7l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at205p7l9a18r65419 : Cell 205 823 7 9 18 false 65419 :=
  at205p7l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at205p7l9a18r65423 : Cell 205 823 7 9 18 false 65423 :=
  at205p7l9batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at205p7l9m18r65416 : Cell 205 823 7 9 18 true 65416 :=
  at205p7l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p7l9m18r65426 : Cell 205 823 7 9 18 true 65426 :=
  at205p7l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p7l9m18r65414 : Cell 205 823 7 9 18 true 65414 :=
  at205p7l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p7l9m18r65425 : Cell 205 823 7 9 18 true 65425 :=
  at205p7l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p7l9m18r65415 : Cell 205 823 7 9 18 true 65415 :=
  at205p7l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p7l9m18r65424 : Cell 205 823 7 9 18 true 65424 :=
  (Cell.halves (i := 7) (l := 9) at205p14l10m18r65424 at205p15l10m18r65424)

theorem at205p7l9m18r65417 : Cell 205 823 7 9 18 true 65417 :=
  (Cell.halves (i := 7) (l := 9) at205p14l10m18r65417 at205p15l10m18r65417)

theorem at205p7l9m18r65421 : Cell 205 823 7 9 18 true 65421 :=
  (Cell.halves (i := 7) (l := 9) at205p14l10m18r65421 at205p15l10m18r65421)

theorem at205p7l9m18r65419 : Cell 205 823 7 9 18 true 65419 :=
  (Cell.halves (i := 7) (l := 9) at205p14l10m18r65419 at205p15l10m18r65419)

theorem at205p7l9m18r65423 : Cell 205 823 7 9 18 true 65423 :=
  (Cell.halves (i := 7) (l := 9) at205p14l10m18r65423 at205p15l10m18r65423)

end CollatzLocal.Narrow.TwinClaim
end
