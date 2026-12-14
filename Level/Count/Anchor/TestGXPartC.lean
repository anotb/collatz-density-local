module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixL
public import Level.Count.Angles.PrefixQ
public import Level.Count.Angles.PrefixD
public import Level.Count.Angles.PrefixV
public import Level.Count.Angles.PrefixAA
public import Level.Count.Angles.PrefixG

/-! # The unmarked estimate at binary skip 205 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at205p4l10batch0 : List Branch :=
  [⟨17, false, 65416, [], 0x0092148b0000138b0000⟩,
   ⟨17, true, 65416, [], 0x0092138b0000⟩,
   ⟨17, true, 65417, [], 0x0092⟩,
   ⟨17, true, 65421, [], 0x0092⟩,
   ⟨17, true, 65419, [], 0x0092⟩,
   ⟨17, true, 65423, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p4l10batch0Ok : proved 205 823 4 10 at205p4l10batch0 := by
  apply History.verify_sound (p := prefix4p10u205) prefix4p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at205p4l10a18r65416 : Cell 205 823 4 10 18 false 65416 :=
  at205p4l10batch0Ok.1

theorem at205p4l10m18r65416 : Cell 205 823 4 10 18 true 65416 :=
  at205p4l10batch0Ok.2.1

theorem at205p4l10m18r65417 : Cell 205 823 4 10 18 true 65417 :=
  at205p4l10batch0Ok.2.2.1

theorem at205p4l10m18r65421 : Cell 205 823 4 10 18 true 65421 :=
  at205p4l10batch0Ok.2.2.2.1

theorem at205p4l10m18r65419 : Cell 205 823 4 10 18 true 65419 :=
  at205p4l10batch0Ok.2.2.2.2.1

theorem at205p4l10m18r65423 : Cell 205 823 4 10 18 true 65423 :=
  at205p4l10batch0Ok.2.2.2.2.2.1

private def at205p5l10batch0 : List Branch :=
  [⟨17, false, 65416, [], 0x0092⟩,
   ⟨17, true, 65416, [], 0x0092⟩,
   ⟨17, true, 65417, [], 0x0092198b0000188b0000178b0000168b0000158b0000148b0000138b0000⟩,
   ⟨17, true, 65421, [], 0x0092148b0000138b0000⟩,
   ⟨17, true, 65419, [], 0x0092138b0000⟩,
   ⟨17, true, 65423, [], 0x0092138b0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p5l10batch0Ok : proved 205 823 5 10 at205p5l10batch0 := by
  apply History.verify_sound (p := prefix5p10u205) prefix5p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at205p5l10a18r65416 : Cell 205 823 5 10 18 false 65416 :=
  at205p5l10batch0Ok.1

theorem at205p5l10m18r65416 : Cell 205 823 5 10 18 true 65416 :=
  at205p5l10batch0Ok.2.1

theorem at205p5l10m18r65417 : Cell 205 823 5 10 18 true 65417 :=
  at205p5l10batch0Ok.2.2.1

theorem at205p5l10m18r65421 : Cell 205 823 5 10 18 true 65421 :=
  at205p5l10batch0Ok.2.2.2.1

theorem at205p5l10m18r65419 : Cell 205 823 5 10 18 true 65419 :=
  at205p5l10batch0Ok.2.2.2.2.1

theorem at205p5l10m18r65423 : Cell 205 823 5 10 18 true 65423 :=
  at205p5l10batch0Ok.2.2.2.2.2.1

private def at205p2l9batch0 : List Branch :=
  [⟨17, false, 65415, [], 0x0092⟩,
   ⟨17, true, 65424, [], 0x0092⟩,
   ⟨17, true, 65420, [], 0x0092⟩,
   ⟨17, true, 65418, [], 0x0092⟩,
   ⟨17, true, 65414, [], 0x0092⟩,
   ⟨17, true, 65422, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p2l9batch0Ok : proved 205 823 2 9 at205p2l9batch0 := by
  apply History.verify_sound (p := prefix2p9u205) prefix2p9u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at205p2l9a18r65415 : Cell 205 823 2 9 18 false 65415 :=
  at205p2l9batch0Ok.1

theorem at205p2l9m18r65424 : Cell 205 823 2 9 18 true 65424 :=
  at205p2l9batch0Ok.2.1

theorem at205p2l9m18r65420 : Cell 205 823 2 9 18 true 65420 :=
  at205p2l9batch0Ok.2.2.1

theorem at205p2l9m18r65418 : Cell 205 823 2 9 18 true 65418 :=
  at205p2l9batch0Ok.2.2.2.1

theorem at205p2l9m18r65414 : Cell 205 823 2 9 18 true 65414 :=
  at205p2l9batch0Ok.2.2.2.2.1

theorem at205p2l9m18r65422 : Cell 205 823 2 9 18 true 65422 :=
  at205p2l9batch0Ok.2.2.2.2.2.1

theorem at205p2l9a18r65416 : Cell 205 823 2 9 18 false 65416 :=
  (Cell.halves (i := 2) (l := 9) at205p4l10a18r65416 at205p5l10a18r65416)

theorem at205p2l9m18r65416 : Cell 205 823 2 9 18 true 65416 :=
  (Cell.halves (i := 2) (l := 9) at205p4l10m18r65416 at205p5l10m18r65416)

theorem at205p2l9m18r65417 : Cell 205 823 2 9 18 true 65417 :=
  (Cell.halves (i := 2) (l := 9) at205p4l10m18r65417 at205p5l10m18r65417)

theorem at205p2l9m18r65421 : Cell 205 823 2 9 18 true 65421 :=
  (Cell.halves (i := 2) (l := 9) at205p4l10m18r65421 at205p5l10m18r65421)

theorem at205p2l9m18r65419 : Cell 205 823 2 9 18 true 65419 :=
  (Cell.halves (i := 2) (l := 9) at205p4l10m18r65419 at205p5l10m18r65419)

theorem at205p2l9m18r65423 : Cell 205 823 2 9 18 true 65423 :=
  (Cell.halves (i := 2) (l := 9) at205p4l10m18r65423 at205p5l10m18r65423)

private def at205p6l10batch0 : List Branch :=
  [⟨17, false, 65415, [], 0x0092⟩,
   ⟨17, true, 65424, [], 0x0092148b0000138b0000⟩,
   ⟨17, true, 65420, [], 0x0092⟩,
   ⟨17, true, 65418, [], 0x0092⟩,
   ⟨17, true, 65414, [], 0x0092138b0000⟩,
   ⟨17, true, 65422, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p6l10batch0Ok : proved 205 823 6 10 at205p6l10batch0 := by
  apply History.verify_sound (p := prefix6p10u205) prefix6p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at205p6l10a18r65415 : Cell 205 823 6 10 18 false 65415 :=
  at205p6l10batch0Ok.1

theorem at205p6l10m18r65424 : Cell 205 823 6 10 18 true 65424 :=
  at205p6l10batch0Ok.2.1

theorem at205p6l10m18r65420 : Cell 205 823 6 10 18 true 65420 :=
  at205p6l10batch0Ok.2.2.1

theorem at205p6l10m18r65418 : Cell 205 823 6 10 18 true 65418 :=
  at205p6l10batch0Ok.2.2.2.1

theorem at205p6l10m18r65414 : Cell 205 823 6 10 18 true 65414 :=
  at205p6l10batch0Ok.2.2.2.2.1

theorem at205p6l10m18r65422 : Cell 205 823 6 10 18 true 65422 :=
  at205p6l10batch0Ok.2.2.2.2.2.1

private def at205p7l10batch0 : List Branch :=
  [⟨17, false, 65415, [], 0x0f90⟩,
   ⟨17, true, 65424, [], 0x0092⟩,
   ⟨17, true, 65420, [], 0x0092178b0000168b0000158b0000148b0000138b0000⟩,
   ⟨17, true, 65418, [], 0x0092138b0000⟩,
   ⟨17, true, 65414, [], 0x0092⟩,
   ⟨17, true, 65422, [], 0x0092138b0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p7l10batch0Ok : proved 205 823 7 10 at205p7l10batch0 := by
  apply History.verify_sound (p := prefix7p10u205) prefix7p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at205p7l10a18r65415 : Cell 205 823 7 10 18 false 65415 :=
  at205p7l10batch0Ok.1

theorem at205p7l10m18r65424 : Cell 205 823 7 10 18 true 65424 :=
  at205p7l10batch0Ok.2.1

theorem at205p7l10m18r65420 : Cell 205 823 7 10 18 true 65420 :=
  at205p7l10batch0Ok.2.2.1

theorem at205p7l10m18r65418 : Cell 205 823 7 10 18 true 65418 :=
  at205p7l10batch0Ok.2.2.2.1

theorem at205p7l10m18r65414 : Cell 205 823 7 10 18 true 65414 :=
  at205p7l10batch0Ok.2.2.2.2.1

theorem at205p7l10m18r65422 : Cell 205 823 7 10 18 true 65422 :=
  at205p7l10batch0Ok.2.2.2.2.2.1

private def at205p3l9batch0 : List Branch :=
  [⟨17, false, 65416, [], 0x0092⟩,
   ⟨17, true, 65416, [], 0x0092⟩,
   ⟨17, true, 65417, [], 0x0092⟩,
   ⟨17, true, 65421, [], 0x0092⟩,
   ⟨17, true, 65419, [], 0x0092⟩,
   ⟨17, true, 65423, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p3l9batch0Ok : proved 205 823 3 9 at205p3l9batch0 := by
  apply History.verify_sound (p := prefix3p9u205) prefix3p9u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at205p3l9a18r65416 : Cell 205 823 3 9 18 false 65416 :=
  at205p3l9batch0Ok.1

theorem at205p3l9m18r65416 : Cell 205 823 3 9 18 true 65416 :=
  at205p3l9batch0Ok.2.1

theorem at205p3l9m18r65417 : Cell 205 823 3 9 18 true 65417 :=
  at205p3l9batch0Ok.2.2.1

theorem at205p3l9m18r65421 : Cell 205 823 3 9 18 true 65421 :=
  at205p3l9batch0Ok.2.2.2.1

theorem at205p3l9m18r65419 : Cell 205 823 3 9 18 true 65419 :=
  at205p3l9batch0Ok.2.2.2.2.1

theorem at205p3l9m18r65423 : Cell 205 823 3 9 18 true 65423 :=
  at205p3l9batch0Ok.2.2.2.2.2.1

theorem at205p3l9a18r65415 : Cell 205 823 3 9 18 false 65415 :=
  (Cell.halves (i := 3) (l := 9) at205p6l10a18r65415 at205p7l10a18r65415)

theorem at205p3l9m18r65424 : Cell 205 823 3 9 18 true 65424 :=
  (Cell.halves (i := 3) (l := 9) at205p6l10m18r65424 at205p7l10m18r65424)

theorem at205p3l9m18r65420 : Cell 205 823 3 9 18 true 65420 :=
  (Cell.halves (i := 3) (l := 9) at205p6l10m18r65420 at205p7l10m18r65420)

theorem at205p3l9m18r65418 : Cell 205 823 3 9 18 true 65418 :=
  (Cell.halves (i := 3) (l := 9) at205p6l10m18r65418 at205p7l10m18r65418)

theorem at205p3l9m18r65414 : Cell 205 823 3 9 18 true 65414 :=
  (Cell.halves (i := 3) (l := 9) at205p6l10m18r65414 at205p7l10m18r65414)

theorem at205p3l9m18r65422 : Cell 205 823 3 9 18 true 65422 :=
  (Cell.halves (i := 3) (l := 9) at205p6l10m18r65422 at205p7l10m18r65422)

end CollatzLocal.Narrow.TwinClaim
end
