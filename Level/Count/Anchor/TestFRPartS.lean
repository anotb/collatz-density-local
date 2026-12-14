module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixDK
public import Level.Count.Angles.PrefixCL
public import Level.Count.Angles.PrefixAU
public import Level.Count.Angles.PrefixBZ
public import Level.Count.Angles.PrefixCA
public import Level.Count.Angles.PrefixAW
public import Level.Count.Angles.PrefixCO
public import Level.Count.Angles.PrefixDP
public import Level.Count.Angles.PrefixAY
public import Level.Count.Angles.PrefixCP
public import Level.Count.Angles.PrefixCQ
public import Level.Count.Angles.PrefixAZ
public import Level.Count.Angles.PrefixY

/-! # The unmarked estimate at binary skip 173 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at173p24l10batch0 : List Branch :=
  [⟨17, false, 65441, [], 0x0b801475000013750000⟩,
   ⟨17, false, 65437, [], 0x0f7d⟩,
   ⟨17, false, 65439, [], 0x0c7f13750000⟩,
   ⟨17, true, 65437, [], 0x0e7e⟩,
   ⟨17, true, 65439, [], 0x0f7e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p24l10batch0Ok : proved 173 802 24 10 at173p24l10batch0 := by
  apply History.verify_sound (p := prefix24p10u173) prefix24p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at173p24l10a18r65441 : Cell 173 802 24 10 18 false 65441 :=
  at173p24l10batch0Ok.1

theorem at173p24l10a18r65437 : Cell 173 802 24 10 18 false 65437 :=
  at173p24l10batch0Ok.2.1

theorem at173p24l10a18r65439 : Cell 173 802 24 10 18 false 65439 :=
  at173p24l10batch0Ok.2.2.1

theorem at173p24l10m18r65437 : Cell 173 802 24 10 18 true 65437 :=
  at173p24l10batch0Ok.2.2.2.1

theorem at173p24l10m18r65439 : Cell 173 802 24 10 18 true 65439 :=
  at173p24l10batch0Ok.2.2.2.2.1

private def at173p25l10batch0 : List Branch :=
  [⟨17, false, 65441, [], 0x0b7f⟩,
   ⟨17, false, 65437, [], 0x0c7f⟩,
   ⟨17, false, 65439, [], 0x0c7f⟩,
   ⟨17, true, 65437, [], 0x0d7f⟩,
   ⟨17, true, 65439, [], 0x0d7f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p25l10batch0Ok : proved 173 802 25 10 at173p25l10batch0 := by
  apply History.verify_sound (p := prefix25p10u173) prefix25p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at173p25l10a18r65441 : Cell 173 802 25 10 18 false 65441 :=
  at173p25l10batch0Ok.1

theorem at173p25l10a18r65437 : Cell 173 802 25 10 18 false 65437 :=
  at173p25l10batch0Ok.2.1

theorem at173p25l10a18r65439 : Cell 173 802 25 10 18 false 65439 :=
  at173p25l10batch0Ok.2.2.1

theorem at173p25l10m18r65437 : Cell 173 802 25 10 18 true 65437 :=
  at173p25l10batch0Ok.2.2.2.1

theorem at173p25l10m18r65439 : Cell 173 802 25 10 18 true 65439 :=
  at173p25l10batch0Ok.2.2.2.2.1

private def at173p12l9batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0d7e⟩,
   ⟨17, false, 65436, [], 0x0e7d⟩,
   ⟨17, false, 65442, [], 0x0c7e⟩,
   ⟨17, false, 65438, [], 0x0e7e⟩,
   ⟨17, false, 65435, [], 0x0d7e⟩,
   ⟨17, true, 65440, [], 0x0d7f⟩,
   ⟨17, true, 65436, [], 0x0d7f⟩,
   ⟨17, true, 65442, [], 0x0d7e⟩,
   ⟨17, true, 65434, [], 0x0d7e⟩,
   ⟨17, true, 65438, [], 0x0e7f⟩,
   ⟨17, true, 65441, [], 0x0e7e⟩,
   ⟨17, true, 65435, [], 0x0d7e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p12l9batch0Ok : proved 173 802 12 9 at173p12l9batch0 := by
  apply History.verify_sound (p := prefix12p9u173) prefix12p9u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at173p12l9a18r65440 : Cell 173 802 12 9 18 false 65440 :=
  at173p12l9batch0Ok.1

theorem at173p12l9a18r65436 : Cell 173 802 12 9 18 false 65436 :=
  at173p12l9batch0Ok.2.1

theorem at173p12l9a18r65442 : Cell 173 802 12 9 18 false 65442 :=
  at173p12l9batch0Ok.2.2.1

theorem at173p12l9a18r65438 : Cell 173 802 12 9 18 false 65438 :=
  at173p12l9batch0Ok.2.2.2.1

theorem at173p12l9a18r65435 : Cell 173 802 12 9 18 false 65435 :=
  at173p12l9batch0Ok.2.2.2.2.1

theorem at173p12l9m18r65440 : Cell 173 802 12 9 18 true 65440 :=
  at173p12l9batch0Ok.2.2.2.2.2.1

theorem at173p12l9m18r65436 : Cell 173 802 12 9 18 true 65436 :=
  at173p12l9batch0Ok.2.2.2.2.2.2.1

theorem at173p12l9m18r65442 : Cell 173 802 12 9 18 true 65442 :=
  at173p12l9batch0Ok.2.2.2.2.2.2.2.1

theorem at173p12l9m18r65434 : Cell 173 802 12 9 18 true 65434 :=
  at173p12l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at173p12l9m18r65438 : Cell 173 802 12 9 18 true 65438 :=
  at173p12l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at173p12l9m18r65441 : Cell 173 802 12 9 18 true 65441 :=
  at173p12l9batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at173p12l9m18r65435 : Cell 173 802 12 9 18 true 65435 :=
  at173p12l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at173p12l9a18r65441 : Cell 173 802 12 9 18 false 65441 :=
  (Cell.halves (i := 12) (l := 9) at173p24l10a18r65441 at173p25l10a18r65441)

theorem at173p12l9a18r65437 : Cell 173 802 12 9 18 false 65437 :=
  (Cell.halves (i := 12) (l := 9) at173p24l10a18r65437 at173p25l10a18r65437)

theorem at173p12l9a18r65439 : Cell 173 802 12 9 18 false 65439 :=
  (Cell.halves (i := 12) (l := 9) at173p24l10a18r65439 at173p25l10a18r65439)

theorem at173p12l9m18r65437 : Cell 173 802 12 9 18 true 65437 :=
  (Cell.halves (i := 12) (l := 9) at173p24l10m18r65437 at173p25l10m18r65437)

theorem at173p12l9m18r65439 : Cell 173 802 12 9 18 true 65439 :=
  (Cell.halves (i := 12) (l := 9) at173p24l10m18r65439 at173p25l10m18r65439)

private def at173p26l10batch0 : List Branch :=
  [⟨17, true, 65436, [], 0x0c801475000013750000⟩,
   ⟨17, true, 65438, [], 0x0e7e⟩,
   ⟨17, true, 65437, [], 0x0c8013750000⟩,
   ⟨17, true, 65439, [], 0x0c801475000013750000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p26l10batch0Ok : proved 173 802 26 10 at173p26l10batch0 := by
  apply History.verify_sound (p := prefix26p10u173) prefix26p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at173p26l10m18r65436 : Cell 173 802 26 10 18 true 65436 :=
  at173p26l10batch0Ok.1

theorem at173p26l10m18r65438 : Cell 173 802 26 10 18 true 65438 :=
  at173p26l10batch0Ok.2.1

theorem at173p26l10m18r65437 : Cell 173 802 26 10 18 true 65437 :=
  at173p26l10batch0Ok.2.2.1

theorem at173p26l10m18r65439 : Cell 173 802 26 10 18 true 65439 :=
  at173p26l10batch0Ok.2.2.2.1

private def at173p27l10batch0 : List Branch :=
  [⟨17, true, 65436, [], 0x0c7f⟩,
   ⟨17, true, 65438, [], 0x0d7f⟩,
   ⟨17, true, 65437, [], 0x0d7f⟩,
   ⟨17, true, 65439, [], 0x0d7f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p27l10batch0Ok : proved 173 802 27 10 at173p27l10batch0 := by
  apply History.verify_sound (p := prefix27p10u173) prefix27p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at173p27l10m18r65436 : Cell 173 802 27 10 18 true 65436 :=
  at173p27l10batch0Ok.1

theorem at173p27l10m18r65438 : Cell 173 802 27 10 18 true 65438 :=
  at173p27l10batch0Ok.2.1

theorem at173p27l10m18r65437 : Cell 173 802 27 10 18 true 65437 :=
  at173p27l10batch0Ok.2.2.1

theorem at173p27l10m18r65439 : Cell 173 802 27 10 18 true 65439 :=
  at173p27l10batch0Ok.2.2.2.1

private def at173p13l9batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0d7e⟩,
   ⟨17, false, 65436, [], 0x0d7e⟩,
   ⟨17, false, 65442, [], 0x0b7f⟩,
   ⟨17, false, 65438, [], 0x0d7e⟩,
   ⟨17, false, 65441, [], 0x0c7e⟩,
   ⟨17, false, 65437, [], 0x0d7e⟩,
   ⟨17, false, 65435, [], 0x0c7f⟩,
   ⟨17, false, 65439, [], 0x0d7e⟩,
   ⟨17, true, 65440, [], 0x0e7e⟩,
   ⟨17, true, 65442, [], 0x0c7f⟩,
   ⟨17, true, 65434, [], 0x0e7c⟩,
   ⟨17, true, 65441, [], 0x0e7d⟩,
   ⟨17, true, 65435, [], 0x0c7f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p13l9batch0Ok : proved 173 802 13 9 at173p13l9batch0 := by
  apply History.verify_sound (p := prefix13p9u173) prefix13p9u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at173p13l9a18r65440 : Cell 173 802 13 9 18 false 65440 :=
  at173p13l9batch0Ok.1

theorem at173p13l9a18r65436 : Cell 173 802 13 9 18 false 65436 :=
  at173p13l9batch0Ok.2.1

theorem at173p13l9a18r65442 : Cell 173 802 13 9 18 false 65442 :=
  at173p13l9batch0Ok.2.2.1

theorem at173p13l9a18r65438 : Cell 173 802 13 9 18 false 65438 :=
  at173p13l9batch0Ok.2.2.2.1

theorem at173p13l9a18r65441 : Cell 173 802 13 9 18 false 65441 :=
  at173p13l9batch0Ok.2.2.2.2.1

theorem at173p13l9a18r65437 : Cell 173 802 13 9 18 false 65437 :=
  at173p13l9batch0Ok.2.2.2.2.2.1

theorem at173p13l9a18r65435 : Cell 173 802 13 9 18 false 65435 :=
  at173p13l9batch0Ok.2.2.2.2.2.2.1

theorem at173p13l9a18r65439 : Cell 173 802 13 9 18 false 65439 :=
  at173p13l9batch0Ok.2.2.2.2.2.2.2.1

theorem at173p13l9m18r65440 : Cell 173 802 13 9 18 true 65440 :=
  at173p13l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at173p13l9m18r65442 : Cell 173 802 13 9 18 true 65442 :=
  at173p13l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at173p13l9m18r65434 : Cell 173 802 13 9 18 true 65434 :=
  at173p13l9batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at173p13l9m18r65441 : Cell 173 802 13 9 18 true 65441 :=
  at173p13l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at173p13l9m18r65435 : Cell 173 802 13 9 18 true 65435 :=
  at173p13l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at173p13l9m18r65436 : Cell 173 802 13 9 18 true 65436 :=
  (Cell.halves (i := 13) (l := 9) at173p26l10m18r65436 at173p27l10m18r65436)

theorem at173p13l9m18r65438 : Cell 173 802 13 9 18 true 65438 :=
  (Cell.halves (i := 13) (l := 9) at173p26l10m18r65438 at173p27l10m18r65438)

theorem at173p13l9m18r65437 : Cell 173 802 13 9 18 true 65437 :=
  (Cell.halves (i := 13) (l := 9) at173p26l10m18r65437 at173p27l10m18r65437)

theorem at173p13l9m18r65439 : Cell 173 802 13 9 18 true 65439 :=
  (Cell.halves (i := 13) (l := 9) at173p26l10m18r65439 at173p27l10m18r65439)

private def at173p28l10batch0 : List Branch :=
  [⟨17, true, 65440, [], 0x0f7d⟩,
   ⟨17, true, 65438, [], 0x0b811475000013750000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p28l10batch0Ok : proved 173 802 28 10 at173p28l10batch0 := by
  apply History.verify_sound (p := prefix28p10u173) prefix28p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at173p28l10m18r65440 : Cell 173 802 28 10 18 true 65440 :=
  at173p28l10batch0Ok.1

theorem at173p28l10m18r65438 : Cell 173 802 28 10 18 true 65438 :=
  at173p28l10batch0Ok.2.1

private def at173p29l10batch0 : List Branch :=
  [⟨17, true, 65440, [], 0x0c7f⟩,
   ⟨17, true, 65438, [], 0x0d7f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p29l10batch0Ok : proved 173 802 29 10 at173p29l10batch0 := by
  apply History.verify_sound (p := prefix29p10u173) prefix29p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at173p29l10m18r65440 : Cell 173 802 29 10 18 true 65440 :=
  at173p29l10batch0Ok.1

theorem at173p29l10m18r65438 : Cell 173 802 29 10 18 true 65438 :=
  at173p29l10batch0Ok.2.1

private def at173p14l9batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0c7f⟩,
   ⟨17, false, 65438, [], 0x0c7f⟩,
   ⟨17, true, 65437, [], 0x0e7e⟩,
   ⟨17, true, 65439, [], 0x0f7e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p14l9batch0Ok : proved 173 802 14 9 at173p14l9batch0 := by
  apply History.verify_sound (p := prefix14p9u173) prefix14p9u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at173p14l9a18r65440 : Cell 173 802 14 9 18 false 65440 :=
  at173p14l9batch0Ok.1

theorem at173p14l9a18r65438 : Cell 173 802 14 9 18 false 65438 :=
  at173p14l9batch0Ok.2.1

theorem at173p14l9m18r65437 : Cell 173 802 14 9 18 true 65437 :=
  at173p14l9batch0Ok.2.2.1

theorem at173p14l9m18r65439 : Cell 173 802 14 9 18 true 65439 :=
  at173p14l9batch0Ok.2.2.2.1

theorem at173p14l9m18r65440 : Cell 173 802 14 9 18 true 65440 :=
  (Cell.halves (i := 14) (l := 9) at173p28l10m18r65440 at173p29l10m18r65440)

theorem at173p14l9m18r65438 : Cell 173 802 14 9 18 true 65438 :=
  (Cell.halves (i := 14) (l := 9) at173p28l10m18r65438 at173p29l10m18r65438)

private def at173p30l10batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0e7c⟩,
   ⟨17, false, 65438, [], 0x0b801475000013750000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p30l10batch0Ok : proved 173 802 30 10 at173p30l10batch0 := by
  apply History.verify_sound (p := prefix30p10u173) prefix30p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at173p30l10a18r65440 : Cell 173 802 30 10 18 false 65440 :=
  at173p30l10batch0Ok.1

theorem at173p30l10a18r65438 : Cell 173 802 30 10 18 false 65438 :=
  at173p30l10batch0Ok.2.1

private def at173p31l10batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0b7f⟩,
   ⟨17, false, 65438, [], 0x0c7f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p31l10batch0Ok : proved 173 802 31 10 at173p31l10batch0 := by
  apply History.verify_sound (p := prefix31p10u173) prefix31p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at173p31l10a18r65440 : Cell 173 802 31 10 18 false 65440 :=
  at173p31l10batch0Ok.1

theorem at173p31l10a18r65438 : Cell 173 802 31 10 18 false 65438 :=
  at173p31l10batch0Ok.2.1

private def at173p15l9batch0 : List Branch :=
  [⟨17, true, 65440, [], 0x0e7e⟩,
   ⟨17, true, 65438, [], 0x0e7e⟩,
   ⟨17, true, 65437, [], 0x0e7e⟩,
   ⟨17, true, 65439, [], 0x0e7e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p15l9batch0Ok : proved 173 802 15 9 at173p15l9batch0 := by
  apply History.verify_sound (p := prefix15p9u173) prefix15p9u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at173p15l9m18r65440 : Cell 173 802 15 9 18 true 65440 :=
  at173p15l9batch0Ok.1

theorem at173p15l9m18r65438 : Cell 173 802 15 9 18 true 65438 :=
  at173p15l9batch0Ok.2.1

theorem at173p15l9m18r65437 : Cell 173 802 15 9 18 true 65437 :=
  at173p15l9batch0Ok.2.2.1

theorem at173p15l9m18r65439 : Cell 173 802 15 9 18 true 65439 :=
  at173p15l9batch0Ok.2.2.2.1

theorem at173p15l9a18r65440 : Cell 173 802 15 9 18 false 65440 :=
  (Cell.halves (i := 15) (l := 9) at173p30l10a18r65440 at173p31l10a18r65440)

theorem at173p15l9a18r65438 : Cell 173 802 15 9 18 false 65438 :=
  (Cell.halves (i := 15) (l := 9) at173p30l10a18r65438 at173p31l10a18r65438)

private def at173p7l8batch0 : List Branch :=
  [⟨17, false, 65436, [], 0x0d7e⟩,
   ⟨17, false, 65442, [], 0x0d7c⟩,
   ⟨17, false, 65441, [], 0x0c7e⟩,
   ⟨17, false, 65437, [], 0x0e7e⟩,
   ⟨17, false, 65435, [], 0x0e7c⟩,
   ⟨17, false, 65439, [], 0x0e7e⟩,
   ⟨17, true, 65436, [], 0x0e7e⟩,
   ⟨17, true, 65442, [], 0x0e7d⟩,
   ⟨17, true, 65434, [], 0x0d7e⟩,
   ⟨17, true, 65441, [], 0x0e7e⟩,
   ⟨17, true, 65435, [], 0x0e7d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p7l8batch0Ok : proved 173 802 7 8 at173p7l8batch0 := by
  apply History.verify_sound (p := prefix7p8u173) prefix7p8u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at173p7l8a18r65436 : Cell 173 802 7 8 18 false 65436 :=
  at173p7l8batch0Ok.1

theorem at173p7l8a18r65442 : Cell 173 802 7 8 18 false 65442 :=
  at173p7l8batch0Ok.2.1

theorem at173p7l8a18r65441 : Cell 173 802 7 8 18 false 65441 :=
  at173p7l8batch0Ok.2.2.1

theorem at173p7l8a18r65437 : Cell 173 802 7 8 18 false 65437 :=
  at173p7l8batch0Ok.2.2.2.1

theorem at173p7l8a18r65435 : Cell 173 802 7 8 18 false 65435 :=
  at173p7l8batch0Ok.2.2.2.2.1

theorem at173p7l8a18r65439 : Cell 173 802 7 8 18 false 65439 :=
  at173p7l8batch0Ok.2.2.2.2.2.1

theorem at173p7l8m18r65436 : Cell 173 802 7 8 18 true 65436 :=
  at173p7l8batch0Ok.2.2.2.2.2.2.1

theorem at173p7l8m18r65442 : Cell 173 802 7 8 18 true 65442 :=
  at173p7l8batch0Ok.2.2.2.2.2.2.2.1

theorem at173p7l8m18r65434 : Cell 173 802 7 8 18 true 65434 :=
  at173p7l8batch0Ok.2.2.2.2.2.2.2.2.1

theorem at173p7l8m18r65441 : Cell 173 802 7 8 18 true 65441 :=
  at173p7l8batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at173p7l8m18r65435 : Cell 173 802 7 8 18 true 65435 :=
  at173p7l8batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at173p7l8a18r65440 : Cell 173 802 7 8 18 false 65440 :=
  (Cell.halves (i := 7) (l := 8) at173p14l9a18r65440 at173p15l9a18r65440)

theorem at173p7l8a18r65438 : Cell 173 802 7 8 18 false 65438 :=
  (Cell.halves (i := 7) (l := 8) at173p14l9a18r65438 at173p15l9a18r65438)

theorem at173p7l8m18r65440 : Cell 173 802 7 8 18 true 65440 :=
  (Cell.halves (i := 7) (l := 8) at173p14l9m18r65440 at173p15l9m18r65440)

theorem at173p7l8m18r65438 : Cell 173 802 7 8 18 true 65438 :=
  (Cell.halves (i := 7) (l := 8) at173p14l9m18r65438 at173p15l9m18r65438)

theorem at173p7l8m18r65437 : Cell 173 802 7 8 18 true 65437 :=
  (Cell.halves (i := 7) (l := 8) at173p14l9m18r65437 at173p15l9m18r65437)

theorem at173p7l8m18r65439 : Cell 173 802 7 8 18 true 65439 :=
  (Cell.halves (i := 7) (l := 8) at173p14l9m18r65439 at173p15l9m18r65439)

end CollatzLocal.Narrow.TwinClaim
end
