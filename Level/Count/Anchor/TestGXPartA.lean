module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixDE
public import Level.Count.Angles.PrefixB
public import Level.Count.Angles.PrefixDV
public import Level.Count.Angles.PrefixE
public import Level.Count.Angles.PrefixH
public import Level.Count.Angles.PrefixCW

/-! # The unmarked estimate at binary skip 205 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at205p0l10batch0 : List Branch :=
  [⟨17, false, 65420, [], 0x0092⟩,
   ⟨17, false, 65418, [], 0x0092⟩,
   ⟨17, false, 65422, [], 0x0092⟩,
   ⟨17, true, 65412, [], 0x1190⟩,
   ⟨17, true, 65426, [], 0x0092⟩,
   ⟨17, true, 65425, [], 0x0092158d0000148d0000138d0000⟩,
   ⟨17, true, 65415, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p0l10batch0Ok : proved 205 823 0 10 at205p0l10batch0 := by
  apply History.verify_sound (p := prefix0p10u205) prefix0p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at205p0l10a18r65420 : Cell 205 823 0 10 18 false 65420 :=
  at205p0l10batch0Ok.1

theorem at205p0l10a18r65418 : Cell 205 823 0 10 18 false 65418 :=
  at205p0l10batch0Ok.2.1

theorem at205p0l10a18r65422 : Cell 205 823 0 10 18 false 65422 :=
  at205p0l10batch0Ok.2.2.1

theorem at205p0l10m18r65412 : Cell 205 823 0 10 18 true 65412 :=
  at205p0l10batch0Ok.2.2.2.1

theorem at205p0l10m18r65426 : Cell 205 823 0 10 18 true 65426 :=
  at205p0l10batch0Ok.2.2.2.2.1

theorem at205p0l10m18r65425 : Cell 205 823 0 10 18 true 65425 :=
  at205p0l10batch0Ok.2.2.2.2.2.1

theorem at205p0l10m18r65415 : Cell 205 823 0 10 18 true 65415 :=
  at205p0l10batch0Ok.2.2.2.2.2.2.1

private def at205p1l10batch0 : List Branch :=
  [⟨17, false, 65420, [], 0x0092138c0000⟩,
   ⟨17, false, 65418, [], 0x0092148c0000138c0000⟩,
   ⟨17, false, 65422, [], 0x0092168c0000158c0000148c0000138c0000⟩,
   ⟨17, true, 65412, [], 0x0092⟩,
   ⟨17, true, 65426, [], 0x0f90⟩,
   ⟨17, true, 65425, [], 0x0092⟩,
   ⟨17, true, 65415, [], 0x0092138c0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p1l10batch0Ok : proved 205 823 1 10 at205p1l10batch0 := by
  apply History.verify_sound (p := prefix1p10u205) prefix1p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at205p1l10a18r65420 : Cell 205 823 1 10 18 false 65420 :=
  at205p1l10batch0Ok.1

theorem at205p1l10a18r65418 : Cell 205 823 1 10 18 false 65418 :=
  at205p1l10batch0Ok.2.1

theorem at205p1l10a18r65422 : Cell 205 823 1 10 18 false 65422 :=
  at205p1l10batch0Ok.2.2.1

theorem at205p1l10m18r65412 : Cell 205 823 1 10 18 true 65412 :=
  at205p1l10batch0Ok.2.2.2.1

theorem at205p1l10m18r65426 : Cell 205 823 1 10 18 true 65426 :=
  at205p1l10batch0Ok.2.2.2.2.1

theorem at205p1l10m18r65425 : Cell 205 823 1 10 18 true 65425 :=
  at205p1l10batch0Ok.2.2.2.2.2.1

theorem at205p1l10m18r65415 : Cell 205 823 1 10 18 true 65415 :=
  at205p1l10batch0Ok.2.2.2.2.2.2.1

private def at205p0l9batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0092⟩,
   ⟨17, false, 27092, [], 0x0092⟩,
   ⟨17, false, 65414, [], 0x0092⟩,
   ⟨17, false, 65417, [], 0x0092⟩,
   ⟨17, false, 65433, [], 0x118d⟩,
   ⟨17, false, 65421, [], 0x0092⟩,
   ⟨17, false, 65419, [], 0x0092⟩,
   ⟨17, false, 65423, [], 0x0092⟩,
   ⟨17, true, 65413, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p0l9batch0Ok : proved 205 823 0 9 at205p0l9batch0 := by
  apply History.verify_sound (p := prefix0p9u205) prefix0p9u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at205p0l9a18r65424 : Cell 205 823 0 9 18 false 65424 :=
  at205p0l9batch0Ok.1

theorem at205p0l9a18r27092 : Cell 205 823 0 9 18 false 27092 :=
  at205p0l9batch0Ok.2.1

theorem at205p0l9a18r65414 : Cell 205 823 0 9 18 false 65414 :=
  at205p0l9batch0Ok.2.2.1

theorem at205p0l9a18r65417 : Cell 205 823 0 9 18 false 65417 :=
  at205p0l9batch0Ok.2.2.2.1

theorem at205p0l9a18r65433 : Cell 205 823 0 9 18 false 65433 :=
  at205p0l9batch0Ok.2.2.2.2.1

theorem at205p0l9a18r65421 : Cell 205 823 0 9 18 false 65421 :=
  at205p0l9batch0Ok.2.2.2.2.2.1

theorem at205p0l9a18r65419 : Cell 205 823 0 9 18 false 65419 :=
  at205p0l9batch0Ok.2.2.2.2.2.2.1

theorem at205p0l9a18r65423 : Cell 205 823 0 9 18 false 65423 :=
  at205p0l9batch0Ok.2.2.2.2.2.2.2.1

theorem at205p0l9m18r65413 : Cell 205 823 0 9 18 true 65413 :=
  at205p0l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at205p0l9a18r65420 : Cell 205 823 0 9 18 false 65420 :=
  (Cell.halves (i := 0) (l := 9) at205p0l10a18r65420 at205p1l10a18r65420)

theorem at205p0l9a18r65418 : Cell 205 823 0 9 18 false 65418 :=
  (Cell.halves (i := 0) (l := 9) at205p0l10a18r65418 at205p1l10a18r65418)

theorem at205p0l9a18r65422 : Cell 205 823 0 9 18 false 65422 :=
  (Cell.halves (i := 0) (l := 9) at205p0l10a18r65422 at205p1l10a18r65422)

theorem at205p0l9m18r65412 : Cell 205 823 0 9 18 true 65412 :=
  (Cell.halves (i := 0) (l := 9) at205p0l10m18r65412 at205p1l10m18r65412)

theorem at205p0l9m18r65426 : Cell 205 823 0 9 18 true 65426 :=
  (Cell.halves (i := 0) (l := 9) at205p0l10m18r65426 at205p1l10m18r65426)

theorem at205p0l9m18r65425 : Cell 205 823 0 9 18 true 65425 :=
  (Cell.halves (i := 0) (l := 9) at205p0l10m18r65425 at205p1l10m18r65425)

theorem at205p0l9m18r65415 : Cell 205 823 0 9 18 true 65415 :=
  (Cell.halves (i := 0) (l := 9) at205p0l10m18r65415 at205p1l10m18r65415)

private def at205p2l10batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0092138c0000⟩,
   ⟨17, false, 65417, [], 0x0092⟩,
   ⟨17, false, 65421, [], 0x0092⟩,
   ⟨17, false, 65419, [], 0x0092⟩,
   ⟨17, false, 65423, [], 0x0092⟩,
   ⟨17, true, 65413, [], 0x0092138c0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p2l10batch0Ok : proved 205 823 2 10 at205p2l10batch0 := by
  apply History.verify_sound (p := prefix2p10u205) prefix2p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at205p2l10a18r65424 : Cell 205 823 2 10 18 false 65424 :=
  at205p2l10batch0Ok.1

theorem at205p2l10a18r65417 : Cell 205 823 2 10 18 false 65417 :=
  at205p2l10batch0Ok.2.1

theorem at205p2l10a18r65421 : Cell 205 823 2 10 18 false 65421 :=
  at205p2l10batch0Ok.2.2.1

theorem at205p2l10a18r65419 : Cell 205 823 2 10 18 false 65419 :=
  at205p2l10batch0Ok.2.2.2.1

theorem at205p2l10a18r65423 : Cell 205 823 2 10 18 false 65423 :=
  at205p2l10batch0Ok.2.2.2.2.1

theorem at205p2l10m18r65413 : Cell 205 823 2 10 18 true 65413 :=
  at205p2l10batch0Ok.2.2.2.2.2.1

private def at205p3l10batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0092⟩,
   ⟨17, false, 65417, [], 0x0092138b0000⟩,
   ⟨17, false, 65421, [], 0x0092138b0000⟩,
   ⟨17, false, 65419, [], 0x0092148b0000138b0000⟩,
   ⟨17, false, 65423, [], 0x0092168b0000158b0000148b0000138b0000⟩,
   ⟨17, true, 65413, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p3l10batch0Ok : proved 205 823 3 10 at205p3l10batch0 := by
  apply History.verify_sound (p := prefix3p10u205) prefix3p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at205p3l10a18r65424 : Cell 205 823 3 10 18 false 65424 :=
  at205p3l10batch0Ok.1

theorem at205p3l10a18r65417 : Cell 205 823 3 10 18 false 65417 :=
  at205p3l10batch0Ok.2.1

theorem at205p3l10a18r65421 : Cell 205 823 3 10 18 false 65421 :=
  at205p3l10batch0Ok.2.2.1

theorem at205p3l10a18r65419 : Cell 205 823 3 10 18 false 65419 :=
  at205p3l10batch0Ok.2.2.2.1

theorem at205p3l10a18r65423 : Cell 205 823 3 10 18 false 65423 :=
  at205p3l10batch0Ok.2.2.2.2.1

theorem at205p3l10m18r65413 : Cell 205 823 3 10 18 true 65413 :=
  at205p3l10batch0Ok.2.2.2.2.2.1

private def at205p1l9batch0 : List Branch :=
  [⟨17, false, 27092, [], 0x118b⟩,
   ⟨17, false, 65420, [], 0x0092⟩,
   ⟨17, false, 65418, [], 0x0092⟩,
   ⟨17, false, 65414, [], 0x1191⟩,
   ⟨17, false, 65422, [], 0x0092⟩,
   ⟨17, false, 65433, [], 0x108b⟩,
   ⟨17, true, 65412, [], 0x0092⟩,
   ⟨17, true, 65426, [], 0x0092⟩,
   ⟨17, true, 65425, [], 0x0092⟩,
   ⟨17, true, 65415, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p1l9batch0Ok : proved 205 823 1 9 at205p1l9batch0 := by
  apply History.verify_sound (p := prefix1p9u205) prefix1p9u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at205p1l9a18r27092 : Cell 205 823 1 9 18 false 27092 :=
  at205p1l9batch0Ok.1

theorem at205p1l9a18r65420 : Cell 205 823 1 9 18 false 65420 :=
  at205p1l9batch0Ok.2.1

theorem at205p1l9a18r65418 : Cell 205 823 1 9 18 false 65418 :=
  at205p1l9batch0Ok.2.2.1

theorem at205p1l9a18r65414 : Cell 205 823 1 9 18 false 65414 :=
  at205p1l9batch0Ok.2.2.2.1

theorem at205p1l9a18r65422 : Cell 205 823 1 9 18 false 65422 :=
  at205p1l9batch0Ok.2.2.2.2.1

theorem at205p1l9a18r65433 : Cell 205 823 1 9 18 false 65433 :=
  at205p1l9batch0Ok.2.2.2.2.2.1

theorem at205p1l9m18r65412 : Cell 205 823 1 9 18 true 65412 :=
  at205p1l9batch0Ok.2.2.2.2.2.2.1

theorem at205p1l9m18r65426 : Cell 205 823 1 9 18 true 65426 :=
  at205p1l9batch0Ok.2.2.2.2.2.2.2.1

theorem at205p1l9m18r65425 : Cell 205 823 1 9 18 true 65425 :=
  at205p1l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at205p1l9m18r65415 : Cell 205 823 1 9 18 true 65415 :=
  at205p1l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at205p1l9a18r65424 : Cell 205 823 1 9 18 false 65424 :=
  (Cell.halves (i := 1) (l := 9) at205p2l10a18r65424 at205p3l10a18r65424)

theorem at205p1l9a18r65417 : Cell 205 823 1 9 18 false 65417 :=
  (Cell.halves (i := 1) (l := 9) at205p2l10a18r65417 at205p3l10a18r65417)

theorem at205p1l9a18r65421 : Cell 205 823 1 9 18 false 65421 :=
  (Cell.halves (i := 1) (l := 9) at205p2l10a18r65421 at205p3l10a18r65421)

theorem at205p1l9a18r65419 : Cell 205 823 1 9 18 false 65419 :=
  (Cell.halves (i := 1) (l := 9) at205p2l10a18r65419 at205p3l10a18r65419)

theorem at205p1l9a18r65423 : Cell 205 823 1 9 18 false 65423 :=
  (Cell.halves (i := 1) (l := 9) at205p2l10a18r65423 at205p3l10a18r65423)

theorem at205p1l9m18r65413 : Cell 205 823 1 9 18 true 65413 :=
  (Cell.halves (i := 1) (l := 9) at205p2l10m18r65413 at205p3l10m18r65413)

end CollatzLocal.Narrow.TwinClaim
end
