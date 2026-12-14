module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixDK
public import Level.Count.Angles.PrefixCL
public import Level.Count.Angles.PrefixAU
public import Level.Count.Angles.PrefixBZ
public import Level.Count.Angles.PrefixCA
public import Level.Count.Angles.PrefixAW
public import Level.Count.Angles.PrefixT
public import Level.Count.Angles.PrefixCO
public import Level.Count.Angles.PrefixDP
public import Level.Count.Angles.PrefixAY
public import Level.Count.Angles.PrefixCP
public import Level.Count.Angles.PrefixCQ
public import Level.Count.Angles.PrefixAZ
public import Level.Count.Angles.PrefixY

/-! # The unmarked estimate at binary skip 205 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at205p24l10batch0 : List Branch :=
  [⟨17, true, 65424, [], 0x0092158a0000148a0000138a0000⟩,
   ⟨17, true, 65422, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p24l10batch0Ok : proved 205 823 24 10 at205p24l10batch0 := by
  apply History.verify_sound (p := prefix24p10u205) prefix24p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at205p24l10m18r65424 : Cell 205 823 24 10 18 true 65424 :=
  at205p24l10batch0Ok.1

theorem at205p24l10m18r65422 : Cell 205 823 24 10 18 true 65422 :=
  at205p24l10batch0Ok.2.1

private def at205p25l10batch0 : List Branch :=
  [⟨17, true, 65424, [], 0x0092⟩,
   ⟨17, true, 65422, [], 0x0092138a0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p25l10batch0Ok : proved 205 823 25 10 at205p25l10batch0 := by
  apply History.verify_sound (p := prefix25p10u205) prefix25p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at205p25l10m18r65424 : Cell 205 823 25 10 18 true 65424 :=
  at205p25l10batch0Ok.1

theorem at205p25l10m18r65422 : Cell 205 823 25 10 18 true 65422 :=
  at205p25l10batch0Ok.2.1

private def at205p12l9batch0 : List Branch :=
  [⟨17, true, 65420, [], 0x0092⟩,
   ⟨17, true, 65418, [], 0x0092⟩,
   ⟨17, true, 65425, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p12l9batch0Ok : proved 205 823 12 9 at205p12l9batch0 := by
  apply History.verify_sound (p := prefix12p9u205) prefix12p9u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at205p12l9m18r65420 : Cell 205 823 12 9 18 true 65420 :=
  at205p12l9batch0Ok.1

theorem at205p12l9m18r65418 : Cell 205 823 12 9 18 true 65418 :=
  at205p12l9batch0Ok.2.1

theorem at205p12l9m18r65425 : Cell 205 823 12 9 18 true 65425 :=
  at205p12l9batch0Ok.2.2.1

theorem at205p12l9m18r65424 : Cell 205 823 12 9 18 true 65424 :=
  (Cell.halves (i := 12) (l := 9) at205p24l10m18r65424 at205p25l10m18r65424)

theorem at205p12l9m18r65422 : Cell 205 823 12 9 18 true 65422 :=
  (Cell.halves (i := 12) (l := 9) at205p24l10m18r65422 at205p25l10m18r65422)

private def at205p26l10batch0 : List Branch :=
  [⟨17, true, 65420, [], 0x0092148a0000138a0000⟩,
   ⟨17, true, 65418, [], 0x0f91⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p26l10batch0Ok : proved 205 823 26 10 at205p26l10batch0 := by
  apply History.verify_sound (p := prefix26p10u205) prefix26p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at205p26l10m18r65420 : Cell 205 823 26 10 18 true 65420 :=
  at205p26l10batch0Ok.1

theorem at205p26l10m18r65418 : Cell 205 823 26 10 18 true 65418 :=
  at205p26l10batch0Ok.2.1

private def at205p27l10batch0 : List Branch :=
  [⟨17, true, 65420, [], 0x0092⟩,
   ⟨17, true, 65418, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p27l10batch0Ok : proved 205 823 27 10 at205p27l10batch0 := by
  apply History.verify_sound (p := prefix27p10u205) prefix27p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at205p27l10m18r65420 : Cell 205 823 27 10 18 true 65420 :=
  at205p27l10batch0Ok.1

theorem at205p27l10m18r65418 : Cell 205 823 27 10 18 true 65418 :=
  at205p27l10batch0Ok.2.1

private def at205p13l9batch0 : List Branch :=
  [⟨17, true, 65424, [], 0x0092⟩,
   ⟨17, true, 65422, [], 0x0092⟩,
   ⟨17, true, 65425, [], 0x0e91⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p13l9batch0Ok : proved 205 823 13 9 at205p13l9batch0 := by
  apply History.verify_sound (p := prefix13p9u205) prefix13p9u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at205p13l9m18r65424 : Cell 205 823 13 9 18 true 65424 :=
  at205p13l9batch0Ok.1

theorem at205p13l9m18r65422 : Cell 205 823 13 9 18 true 65422 :=
  at205p13l9batch0Ok.2.1

theorem at205p13l9m18r65425 : Cell 205 823 13 9 18 true 65425 :=
  at205p13l9batch0Ok.2.2.1

theorem at205p13l9m18r65420 : Cell 205 823 13 9 18 true 65420 :=
  (Cell.halves (i := 13) (l := 9) at205p26l10m18r65420 at205p27l10m18r65420)

theorem at205p13l9m18r65418 : Cell 205 823 13 9 18 true 65418 :=
  (Cell.halves (i := 13) (l := 9) at205p26l10m18r65418 at205p27l10m18r65418)

private def at205p6l8batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0092⟩,
   ⟨17, false, 65420, [], 0x0092⟩,
   ⟨17, false, 65418, [], 0x0092⟩,
   ⟨17, false, 65422, [], 0x0092⟩,
   ⟨17, false, 65425, [], 0x0e91⟩,
   ⟨17, false, 65417, [], 0x0092⟩,
   ⟨17, false, 65421, [], 0x0092⟩,
   ⟨17, false, 65419, [], 0x0092⟩,
   ⟨17, false, 65423, [], 0x0092⟩,
   ⟨17, true, 65426, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p6l8batch0Ok : proved 205 823 6 8 at205p6l8batch0 := by
  apply History.verify_sound (p := prefix6p8u205) prefix6p8u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at205p6l8a18r65424 : Cell 205 823 6 8 18 false 65424 :=
  at205p6l8batch0Ok.1

theorem at205p6l8a18r65420 : Cell 205 823 6 8 18 false 65420 :=
  at205p6l8batch0Ok.2.1

theorem at205p6l8a18r65418 : Cell 205 823 6 8 18 false 65418 :=
  at205p6l8batch0Ok.2.2.1

theorem at205p6l8a18r65422 : Cell 205 823 6 8 18 false 65422 :=
  at205p6l8batch0Ok.2.2.2.1

theorem at205p6l8a18r65425 : Cell 205 823 6 8 18 false 65425 :=
  at205p6l8batch0Ok.2.2.2.2.1

theorem at205p6l8a18r65417 : Cell 205 823 6 8 18 false 65417 :=
  at205p6l8batch0Ok.2.2.2.2.2.1

theorem at205p6l8a18r65421 : Cell 205 823 6 8 18 false 65421 :=
  at205p6l8batch0Ok.2.2.2.2.2.2.1

theorem at205p6l8a18r65419 : Cell 205 823 6 8 18 false 65419 :=
  at205p6l8batch0Ok.2.2.2.2.2.2.2.1

theorem at205p6l8a18r65423 : Cell 205 823 6 8 18 false 65423 :=
  at205p6l8batch0Ok.2.2.2.2.2.2.2.2.1

theorem at205p6l8m18r65426 : Cell 205 823 6 8 18 true 65426 :=
  at205p6l8batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at205p6l8m18r65424 : Cell 205 823 6 8 18 true 65424 :=
  (Cell.halves (i := 6) (l := 8) at205p12l9m18r65424 at205p13l9m18r65424)

theorem at205p6l8m18r65420 : Cell 205 823 6 8 18 true 65420 :=
  (Cell.halves (i := 6) (l := 8) at205p12l9m18r65420 at205p13l9m18r65420)

theorem at205p6l8m18r65418 : Cell 205 823 6 8 18 true 65418 :=
  (Cell.halves (i := 6) (l := 8) at205p12l9m18r65418 at205p13l9m18r65418)

theorem at205p6l8m18r65422 : Cell 205 823 6 8 18 true 65422 :=
  (Cell.halves (i := 6) (l := 8) at205p12l9m18r65422 at205p13l9m18r65422)

theorem at205p6l8m18r65425 : Cell 205 823 6 8 18 true 65425 :=
  (Cell.halves (i := 6) (l := 8) at205p12l9m18r65425 at205p13l9m18r65425)

private def at205p28l10batch0 : List Branch :=
  [⟨17, false, 65420, [], 0x0092158a0000148a0000138a0000⟩,
   ⟨17, false, 65422, [], 0x0092138a0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p28l10batch0Ok : proved 205 823 28 10 at205p28l10batch0 := by
  apply History.verify_sound (p := prefix28p10u205) prefix28p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at205p28l10a18r65420 : Cell 205 823 28 10 18 false 65420 :=
  at205p28l10batch0Ok.1

theorem at205p28l10a18r65422 : Cell 205 823 28 10 18 false 65422 :=
  at205p28l10batch0Ok.2.1

private def at205p29l10batch0 : List Branch :=
  [⟨17, false, 65420, [], 0x0092⟩,
   ⟨17, false, 65422, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p29l10batch0Ok : proved 205 823 29 10 at205p29l10batch0 := by
  apply History.verify_sound (p := prefix29p10u205) prefix29p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at205p29l10a18r65420 : Cell 205 823 29 10 18 false 65420 :=
  at205p29l10batch0Ok.1

theorem at205p29l10a18r65422 : Cell 205 823 29 10 18 false 65422 :=
  at205p29l10batch0Ok.2.1

private def at205p14l9batch0 : List Branch :=
  [⟨17, false, 65421, [], 0x0092⟩,
   ⟨17, false, 65419, [], 0x0092⟩,
   ⟨17, false, 65423, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p14l9batch0Ok : proved 205 823 14 9 at205p14l9batch0 := by
  apply History.verify_sound (p := prefix14p9u205) prefix14p9u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at205p14l9a18r65421 : Cell 205 823 14 9 18 false 65421 :=
  at205p14l9batch0Ok.1

theorem at205p14l9a18r65419 : Cell 205 823 14 9 18 false 65419 :=
  at205p14l9batch0Ok.2.1

theorem at205p14l9a18r65423 : Cell 205 823 14 9 18 false 65423 :=
  at205p14l9batch0Ok.2.2.1

theorem at205p14l9a18r65420 : Cell 205 823 14 9 18 false 65420 :=
  (Cell.halves (i := 14) (l := 9) at205p28l10a18r65420 at205p29l10a18r65420)

theorem at205p14l9a18r65422 : Cell 205 823 14 9 18 false 65422 :=
  (Cell.halves (i := 14) (l := 9) at205p28l10a18r65422 at205p29l10a18r65422)

private def at205p30l10batch0 : List Branch :=
  [⟨17, false, 65421, [], 0x00921489000013890000⟩,
   ⟨17, false, 65419, [], 0x009213890000⟩,
   ⟨17, false, 65423, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p30l10batch0Ok : proved 205 823 30 10 at205p30l10batch0 := by
  apply History.verify_sound (p := prefix30p10u205) prefix30p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at205p30l10a18r65421 : Cell 205 823 30 10 18 false 65421 :=
  at205p30l10batch0Ok.1

theorem at205p30l10a18r65419 : Cell 205 823 30 10 18 false 65419 :=
  at205p30l10batch0Ok.2.1

theorem at205p30l10a18r65423 : Cell 205 823 30 10 18 false 65423 :=
  at205p30l10batch0Ok.2.2.1

private def at205p31l10batch0 : List Branch :=
  [⟨17, false, 65421, [], 0x0092⟩,
   ⟨17, false, 65419, [], 0x0092⟩,
   ⟨17, false, 65423, [], 0x009213890000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p31l10batch0Ok : proved 205 823 31 10 at205p31l10batch0 := by
  apply History.verify_sound (p := prefix31p10u205) prefix31p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at205p31l10a18r65421 : Cell 205 823 31 10 18 false 65421 :=
  at205p31l10batch0Ok.1

theorem at205p31l10a18r65419 : Cell 205 823 31 10 18 false 65419 :=
  at205p31l10batch0Ok.2.1

theorem at205p31l10a18r65423 : Cell 205 823 31 10 18 false 65423 :=
  at205p31l10batch0Ok.2.2.1

private def at205p15l9batch0 : List Branch :=
  [⟨17, false, 65420, [], 0x0092⟩,
   ⟨17, false, 65422, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p15l9batch0Ok : proved 205 823 15 9 at205p15l9batch0 := by
  apply History.verify_sound (p := prefix15p9u205) prefix15p9u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at205p15l9a18r65420 : Cell 205 823 15 9 18 false 65420 :=
  at205p15l9batch0Ok.1

theorem at205p15l9a18r65422 : Cell 205 823 15 9 18 false 65422 :=
  at205p15l9batch0Ok.2.1

theorem at205p15l9a18r65421 : Cell 205 823 15 9 18 false 65421 :=
  (Cell.halves (i := 15) (l := 9) at205p30l10a18r65421 at205p31l10a18r65421)

theorem at205p15l9a18r65419 : Cell 205 823 15 9 18 false 65419 :=
  (Cell.halves (i := 15) (l := 9) at205p30l10a18r65419 at205p31l10a18r65419)

theorem at205p15l9a18r65423 : Cell 205 823 15 9 18 false 65423 :=
  (Cell.halves (i := 15) (l := 9) at205p30l10a18r65423 at205p31l10a18r65423)

private def at205p7l8batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x1191⟩,
   ⟨17, false, 65418, [], 0x0f91⟩,
   ⟨17, false, 65425, [], 0x0092⟩,
   ⟨17, false, 65417, [], 0x0e91⟩,
   ⟨17, true, 65424, [], 0x0092⟩,
   ⟨17, true, 65420, [], 0x0092⟩,
   ⟨17, true, 65426, [], 0x0e90⟩,
   ⟨17, true, 65418, [], 0x0092⟩,
   ⟨17, true, 65422, [], 0x0092⟩,
   ⟨17, true, 65425, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p7l8batch0Ok : proved 205 823 7 8 at205p7l8batch0 := by
  apply History.verify_sound (p := prefix7p8u205) prefix7p8u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at205p7l8a18r65424 : Cell 205 823 7 8 18 false 65424 :=
  at205p7l8batch0Ok.1

theorem at205p7l8a18r65418 : Cell 205 823 7 8 18 false 65418 :=
  at205p7l8batch0Ok.2.1

theorem at205p7l8a18r65425 : Cell 205 823 7 8 18 false 65425 :=
  at205p7l8batch0Ok.2.2.1

theorem at205p7l8a18r65417 : Cell 205 823 7 8 18 false 65417 :=
  at205p7l8batch0Ok.2.2.2.1

theorem at205p7l8m18r65424 : Cell 205 823 7 8 18 true 65424 :=
  at205p7l8batch0Ok.2.2.2.2.1

theorem at205p7l8m18r65420 : Cell 205 823 7 8 18 true 65420 :=
  at205p7l8batch0Ok.2.2.2.2.2.1

theorem at205p7l8m18r65426 : Cell 205 823 7 8 18 true 65426 :=
  at205p7l8batch0Ok.2.2.2.2.2.2.1

theorem at205p7l8m18r65418 : Cell 205 823 7 8 18 true 65418 :=
  at205p7l8batch0Ok.2.2.2.2.2.2.2.1

theorem at205p7l8m18r65422 : Cell 205 823 7 8 18 true 65422 :=
  at205p7l8batch0Ok.2.2.2.2.2.2.2.2.1

theorem at205p7l8m18r65425 : Cell 205 823 7 8 18 true 65425 :=
  at205p7l8batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at205p7l8a18r65420 : Cell 205 823 7 8 18 false 65420 :=
  (Cell.halves (i := 7) (l := 8) at205p14l9a18r65420 at205p15l9a18r65420)

theorem at205p7l8a18r65422 : Cell 205 823 7 8 18 false 65422 :=
  (Cell.halves (i := 7) (l := 8) at205p14l9a18r65422 at205p15l9a18r65422)

theorem at205p7l8a18r65421 : Cell 205 823 7 8 18 false 65421 :=
  (Cell.halves (i := 7) (l := 8) at205p14l9a18r65421 at205p15l9a18r65421)

theorem at205p7l8a18r65419 : Cell 205 823 7 8 18 false 65419 :=
  (Cell.halves (i := 7) (l := 8) at205p14l9a18r65419 at205p15l9a18r65419)

theorem at205p7l8a18r65423 : Cell 205 823 7 8 18 false 65423 :=
  (Cell.halves (i := 7) (l := 8) at205p14l9a18r65423 at205p15l9a18r65423)

end CollatzLocal.Narrow.TwinClaim
end
