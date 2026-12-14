module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBA
public import Level.Count.Angles.PrefixBB
public import Level.Count.Angles.PrefixAE
public import Level.Count.Angles.PrefixBR
public import Level.Count.Angles.PrefixBT
public import Level.Count.Angles.PrefixCH

/-! # The unmarked estimate at binary skip 173 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at173p16l10batch0 : List Branch :=
  [⟨17, false, 65437, [], 0x0d7f⟩,
   ⟨17, false, 65439, [], 0x0d7f⟩,
   ⟨17, true, 65440, [], 0x0c81157600001476000013760000⟩,
   ⟨17, true, 65436, [], 0x0d801476000013760000⟩,
   ⟨17, true, 65438, [], 0x0e8013760000⟩,
   ⟨17, true, 65437, [], 0x0f7f13760000⟩,
   ⟨17, true, 65435, [], 0x0d7f13760000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p16l10batch0Ok : proved 173 802 16 10 at173p16l10batch0 := by
  apply History.verify_sound (p := prefix16p10u173) prefix16p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at173p16l10a18r65437 : Cell 173 802 16 10 18 false 65437 :=
  at173p16l10batch0Ok.1

theorem at173p16l10a18r65439 : Cell 173 802 16 10 18 false 65439 :=
  at173p16l10batch0Ok.2.1

theorem at173p16l10m18r65440 : Cell 173 802 16 10 18 true 65440 :=
  at173p16l10batch0Ok.2.2.1

theorem at173p16l10m18r65436 : Cell 173 802 16 10 18 true 65436 :=
  at173p16l10batch0Ok.2.2.2.1

theorem at173p16l10m18r65438 : Cell 173 802 16 10 18 true 65438 :=
  at173p16l10batch0Ok.2.2.2.2.1

theorem at173p16l10m18r65437 : Cell 173 802 16 10 18 true 65437 :=
  at173p16l10batch0Ok.2.2.2.2.2.1

theorem at173p16l10m18r65435 : Cell 173 802 16 10 18 true 65435 :=
  at173p16l10batch0Ok.2.2.2.2.2.2.1

private def at173p16l10batch1 : List Branch :=
  [⟨17, true, 65439, [], 0x0d801476000013760000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p16l10batch1Ok : proved 173 802 16 10 at173p16l10batch1 := by
  apply History.verify_sound (p := prefix16p10u173) prefix16p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at173p16l10m18r65439 : Cell 173 802 16 10 18 true 65439 :=
  at173p16l10batch1Ok.1

private def at173p17l10batch0 : List Branch :=
  [⟨17, false, 65437, [], 0x0c8013760000⟩,
   ⟨17, false, 65439, [], 0x0b8216760000157600001476000013760000⟩,
   ⟨17, true, 65440, [], 0x0e7f⟩,
   ⟨17, true, 65436, [], 0x0e7f⟩,
   ⟨17, true, 65438, [], 0x0f7f⟩,
   ⟨17, true, 65437, [], 0x0e7f⟩,
   ⟨17, true, 65435, [], 0x0d7f⟩,
   ⟨17, true, 65439, [], 0x0e7f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p17l10batch0Ok : proved 173 802 17 10 at173p17l10batch0 := by
  apply History.verify_sound (p := prefix17p10u173) prefix17p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at173p17l10a18r65437 : Cell 173 802 17 10 18 false 65437 :=
  at173p17l10batch0Ok.1

theorem at173p17l10a18r65439 : Cell 173 802 17 10 18 false 65439 :=
  at173p17l10batch0Ok.2.1

theorem at173p17l10m18r65440 : Cell 173 802 17 10 18 true 65440 :=
  at173p17l10batch0Ok.2.2.1

theorem at173p17l10m18r65436 : Cell 173 802 17 10 18 true 65436 :=
  at173p17l10batch0Ok.2.2.2.1

theorem at173p17l10m18r65438 : Cell 173 802 17 10 18 true 65438 :=
  at173p17l10batch0Ok.2.2.2.2.1

theorem at173p17l10m18r65437 : Cell 173 802 17 10 18 true 65437 :=
  at173p17l10batch0Ok.2.2.2.2.2.1

theorem at173p17l10m18r65435 : Cell 173 802 17 10 18 true 65435 :=
  at173p17l10batch0Ok.2.2.2.2.2.2.1

theorem at173p17l10m18r65439 : Cell 173 802 17 10 18 true 65439 :=
  at173p17l10batch0Ok.2.2.2.2.2.2.2.1

private def at173p8l9batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0d7f⟩,
   ⟨17, false, 65432, [], 0x0c7e⟩,
   ⟨17, false, 65436, [], 0x0e7f⟩,
   ⟨17, false, 65442, [], 0x0c7f⟩,
   ⟨17, false, 65434, [], 0x0f7c⟩,
   ⟨17, false, 65438, [], 0x0e7f⟩,
   ⟨17, false, 65441, [], 0x0e7d⟩,
   ⟨17, false, 65433, [], 0x0c7e⟩,
   ⟨17, false, 65435, [], 0x0d7f⟩,
   ⟨17, true, 65432, [], 0x0c7e⟩,
   ⟨17, true, 65442, [], 0x0d7e⟩,
   ⟨17, true, 65434, [], 0x0e7e⟩,
   ⟨17, true, 65441, [], 0x0e7e⟩,
   ⟨17, true, 65433, [], 0x0e7d⟩,
   ⟨17, true, 65443, [], 0x0c7e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p8l9batch0Ok : proved 173 802 8 9 at173p8l9batch0 := by
  apply History.verify_sound (p := prefix8p9u173) prefix8p9u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at173p8l9a18r65440 : Cell 173 802 8 9 18 false 65440 :=
  at173p8l9batch0Ok.1

theorem at173p8l9a18r65432 : Cell 173 802 8 9 18 false 65432 :=
  at173p8l9batch0Ok.2.1

theorem at173p8l9a18r65436 : Cell 173 802 8 9 18 false 65436 :=
  at173p8l9batch0Ok.2.2.1

theorem at173p8l9a18r65442 : Cell 173 802 8 9 18 false 65442 :=
  at173p8l9batch0Ok.2.2.2.1

theorem at173p8l9a18r65434 : Cell 173 802 8 9 18 false 65434 :=
  at173p8l9batch0Ok.2.2.2.2.1

theorem at173p8l9a18r65438 : Cell 173 802 8 9 18 false 65438 :=
  at173p8l9batch0Ok.2.2.2.2.2.1

theorem at173p8l9a18r65441 : Cell 173 802 8 9 18 false 65441 :=
  at173p8l9batch0Ok.2.2.2.2.2.2.1

theorem at173p8l9a18r65433 : Cell 173 802 8 9 18 false 65433 :=
  at173p8l9batch0Ok.2.2.2.2.2.2.2.1

theorem at173p8l9a18r65435 : Cell 173 802 8 9 18 false 65435 :=
  at173p8l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at173p8l9m18r65432 : Cell 173 802 8 9 18 true 65432 :=
  at173p8l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at173p8l9m18r65442 : Cell 173 802 8 9 18 true 65442 :=
  at173p8l9batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at173p8l9m18r65434 : Cell 173 802 8 9 18 true 65434 :=
  at173p8l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at173p8l9m18r65441 : Cell 173 802 8 9 18 true 65441 :=
  at173p8l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at173p8l9m18r65433 : Cell 173 802 8 9 18 true 65433 :=
  at173p8l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at173p8l9m18r65443 : Cell 173 802 8 9 18 true 65443 :=
  at173p8l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at173p8l9a18r65437 : Cell 173 802 8 9 18 false 65437 :=
  (Cell.halves (i := 8) (l := 9) at173p16l10a18r65437 at173p17l10a18r65437)

theorem at173p8l9a18r65439 : Cell 173 802 8 9 18 false 65439 :=
  (Cell.halves (i := 8) (l := 9) at173p16l10a18r65439 at173p17l10a18r65439)

theorem at173p8l9m18r65440 : Cell 173 802 8 9 18 true 65440 :=
  (Cell.halves (i := 8) (l := 9) at173p16l10m18r65440 at173p17l10m18r65440)

theorem at173p8l9m18r65436 : Cell 173 802 8 9 18 true 65436 :=
  (Cell.halves (i := 8) (l := 9) at173p16l10m18r65436 at173p17l10m18r65436)

theorem at173p8l9m18r65438 : Cell 173 802 8 9 18 true 65438 :=
  (Cell.halves (i := 8) (l := 9) at173p16l10m18r65438 at173p17l10m18r65438)

theorem at173p8l9m18r65437 : Cell 173 802 8 9 18 true 65437 :=
  (Cell.halves (i := 8) (l := 9) at173p16l10m18r65437 at173p17l10m18r65437)

theorem at173p8l9m18r65435 : Cell 173 802 8 9 18 true 65435 :=
  (Cell.halves (i := 8) (l := 9) at173p16l10m18r65435 at173p17l10m18r65435)

theorem at173p8l9m18r65439 : Cell 173 802 8 9 18 true 65439 :=
  (Cell.halves (i := 8) (l := 9) at173p16l10m18r65439 at173p17l10m18r65439)

private def at173p18l10batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0d7e⟩,
   ⟨17, false, 65432, [], 0x0b7f⟩,
   ⟨17, false, 65436, [], 0x0b8116760000157600001476000013760000⟩,
   ⟨17, false, 65442, [], 0x0c7e⟩,
   ⟨17, false, 65434, [], 0x0c7f⟩,
   ⟨17, false, 65438, [], 0x0f7e⟩,
   ⟨17, false, 65441, [], 0x0c7f⟩,
   ⟨17, false, 65433, [], 0x0c7f⟩,
   ⟨17, false, 65437, [], 0x0d7f⟩,
   ⟨17, false, 65435, [], 0x0d7e⟩,
   ⟨17, false, 65439, [], 0x0d7f⟩,
   ⟨17, true, 65440, [], 0x0f7e⟩,
   ⟨17, true, 65432, [], 0x0c7f⟩,
   ⟨17, true, 65436, [], 0x0d8013760000⟩,
   ⟨17, true, 65442, [], 0x0d7e⟩,
   ⟨17, true, 65434, [], 0x0c7f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p18l10batch0Ok : proved 173 802 18 10 at173p18l10batch0 := by
  apply History.verify_sound (p := prefix18p10u173) prefix18p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at173p18l10a18r65440 : Cell 173 802 18 10 18 false 65440 :=
  at173p18l10batch0Ok.1

theorem at173p18l10a18r65432 : Cell 173 802 18 10 18 false 65432 :=
  at173p18l10batch0Ok.2.1

theorem at173p18l10a18r65436 : Cell 173 802 18 10 18 false 65436 :=
  at173p18l10batch0Ok.2.2.1

theorem at173p18l10a18r65442 : Cell 173 802 18 10 18 false 65442 :=
  at173p18l10batch0Ok.2.2.2.1

theorem at173p18l10a18r65434 : Cell 173 802 18 10 18 false 65434 :=
  at173p18l10batch0Ok.2.2.2.2.1

theorem at173p18l10a18r65438 : Cell 173 802 18 10 18 false 65438 :=
  at173p18l10batch0Ok.2.2.2.2.2.1

theorem at173p18l10a18r65441 : Cell 173 802 18 10 18 false 65441 :=
  at173p18l10batch0Ok.2.2.2.2.2.2.1

theorem at173p18l10a18r65433 : Cell 173 802 18 10 18 false 65433 :=
  at173p18l10batch0Ok.2.2.2.2.2.2.2.1

theorem at173p18l10a18r65437 : Cell 173 802 18 10 18 false 65437 :=
  at173p18l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at173p18l10a18r65435 : Cell 173 802 18 10 18 false 65435 :=
  at173p18l10batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at173p18l10a18r65439 : Cell 173 802 18 10 18 false 65439 :=
  at173p18l10batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at173p18l10m18r65440 : Cell 173 802 18 10 18 true 65440 :=
  at173p18l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at173p18l10m18r65432 : Cell 173 802 18 10 18 true 65432 :=
  at173p18l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at173p18l10m18r65436 : Cell 173 802 18 10 18 true 65436 :=
  at173p18l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at173p18l10m18r65442 : Cell 173 802 18 10 18 true 65442 :=
  at173p18l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at173p18l10m18r65434 : Cell 173 802 18 10 18 true 65434 :=
  at173p18l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private def at173p18l10batch1 : List Branch :=
  [⟨17, true, 65438, [], 0x0d801476000013760000⟩,
   ⟨17, true, 65441, [], 0x0d7f⟩,
   ⟨17, true, 65433, [], 0x0c7e⟩,
   ⟨17, true, 65437, [], 0x0e7f⟩,
   ⟨17, true, 65443, [], 0x0d7c⟩,
   ⟨17, true, 65435, [], 0x0e7e⟩,
   ⟨17, true, 65439, [], 0x0e7f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p18l10batch1Ok : proved 173 802 18 10 at173p18l10batch1 := by
  apply History.verify_sound (p := prefix18p10u173) prefix18p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at173p18l10m18r65438 : Cell 173 802 18 10 18 true 65438 :=
  at173p18l10batch1Ok.1

theorem at173p18l10m18r65441 : Cell 173 802 18 10 18 true 65441 :=
  at173p18l10batch1Ok.2.1

theorem at173p18l10m18r65433 : Cell 173 802 18 10 18 true 65433 :=
  at173p18l10batch1Ok.2.2.1

theorem at173p18l10m18r65437 : Cell 173 802 18 10 18 true 65437 :=
  at173p18l10batch1Ok.2.2.2.1

theorem at173p18l10m18r65443 : Cell 173 802 18 10 18 true 65443 :=
  at173p18l10batch1Ok.2.2.2.2.1

theorem at173p18l10m18r65435 : Cell 173 802 18 10 18 true 65435 :=
  at173p18l10batch1Ok.2.2.2.2.2.1

theorem at173p18l10m18r65439 : Cell 173 802 18 10 18 true 65439 :=
  at173p18l10batch1Ok.2.2.2.2.2.2.1

private def at173p19l10batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0c7f⟩,
   ⟨17, false, 65432, [], 0x0c7e⟩,
   ⟨17, false, 65436, [], 0x0d7f⟩,
   ⟨17, false, 65442, [], 0x0b7f⟩,
   ⟨17, false, 65434, [], 0x0c7e⟩,
   ⟨17, false, 65438, [], 0x0d7f⟩,
   ⟨17, false, 65441, [], 0x0c7e⟩,
   ⟨17, false, 65433, [], 0x0c7f⟩,
   ⟨17, false, 65437, [], 0x0e7e⟩,
   ⟨17, false, 65435, [], 0x0c7f⟩,
   ⟨17, false, 65439, [], 0x0e7e⟩,
   ⟨17, true, 65440, [], 0x0e7f⟩,
   ⟨17, true, 65432, [], 0x0b7f⟩,
   ⟨17, true, 65436, [], 0x0e7f⟩,
   ⟨17, true, 65442, [], 0x0c7f⟩,
   ⟨17, true, 65434, [], 0x0c7f⟩,
   ⟨17, true, 65438, [], 0x0e7f⟩,
   ⟨17, true, 65441, [], 0x0b821776000016760000157600001476000013760000⟩,
   ⟨17, true, 65433, [], 0x0c7f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p19l10batch0Ok : proved 173 802 19 10 at173p19l10batch0 := by
  apply History.verify_sound (p := prefix19p10u173) prefix19p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at173p19l10a18r65440 : Cell 173 802 19 10 18 false 65440 :=
  at173p19l10batch0Ok.1

theorem at173p19l10a18r65432 : Cell 173 802 19 10 18 false 65432 :=
  at173p19l10batch0Ok.2.1

theorem at173p19l10a18r65436 : Cell 173 802 19 10 18 false 65436 :=
  at173p19l10batch0Ok.2.2.1

theorem at173p19l10a18r65442 : Cell 173 802 19 10 18 false 65442 :=
  at173p19l10batch0Ok.2.2.2.1

theorem at173p19l10a18r65434 : Cell 173 802 19 10 18 false 65434 :=
  at173p19l10batch0Ok.2.2.2.2.1

theorem at173p19l10a18r65438 : Cell 173 802 19 10 18 false 65438 :=
  at173p19l10batch0Ok.2.2.2.2.2.1

theorem at173p19l10a18r65441 : Cell 173 802 19 10 18 false 65441 :=
  at173p19l10batch0Ok.2.2.2.2.2.2.1

theorem at173p19l10a18r65433 : Cell 173 802 19 10 18 false 65433 :=
  at173p19l10batch0Ok.2.2.2.2.2.2.2.1

theorem at173p19l10a18r65437 : Cell 173 802 19 10 18 false 65437 :=
  at173p19l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at173p19l10a18r65435 : Cell 173 802 19 10 18 false 65435 :=
  at173p19l10batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at173p19l10a18r65439 : Cell 173 802 19 10 18 false 65439 :=
  at173p19l10batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at173p19l10m18r65440 : Cell 173 802 19 10 18 true 65440 :=
  at173p19l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at173p19l10m18r65432 : Cell 173 802 19 10 18 true 65432 :=
  at173p19l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at173p19l10m18r65436 : Cell 173 802 19 10 18 true 65436 :=
  at173p19l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at173p19l10m18r65442 : Cell 173 802 19 10 18 true 65442 :=
  at173p19l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at173p19l10m18r65434 : Cell 173 802 19 10 18 true 65434 :=
  at173p19l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at173p19l10m18r65438 : Cell 173 802 19 10 18 true 65438 :=
  at173p19l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at173p19l10m18r65441 : Cell 173 802 19 10 18 true 65441 :=
  at173p19l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at173p19l10m18r65433 : Cell 173 802 19 10 18 true 65433 :=
  at173p19l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private def at173p19l10batch1 : List Branch :=
  [⟨17, true, 65437, [], 0x0d801476000013760000⟩,
   ⟨17, true, 65443, [], 0x0b7f⟩,
   ⟨17, true, 65435, [], 0x0d7f⟩,
   ⟨17, true, 65439, [], 0x0d8013760000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p19l10batch1Ok : proved 173 802 19 10 at173p19l10batch1 := by
  apply History.verify_sound (p := prefix19p10u173) prefix19p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at173p19l10m18r65437 : Cell 173 802 19 10 18 true 65437 :=
  at173p19l10batch1Ok.1

theorem at173p19l10m18r65443 : Cell 173 802 19 10 18 true 65443 :=
  at173p19l10batch1Ok.2.1

theorem at173p19l10m18r65435 : Cell 173 802 19 10 18 true 65435 :=
  at173p19l10batch1Ok.2.2.1

theorem at173p19l10m18r65439 : Cell 173 802 19 10 18 true 65439 :=
  at173p19l10batch1Ok.2.2.2.1

private def at173p20l10batch0 : List Branch :=
  [⟨17, false, 65438, [], 0x0e7e⟩,
   ⟨17, true, 65440, [], 0x0d7f⟩,
   ⟨17, true, 65438, [], 0x0e7f⟩,
   ⟨17, true, 65437, [], 0x0e7f⟩,
   ⟨17, true, 65439, [], 0x0e7f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p20l10batch0Ok : proved 173 802 20 10 at173p20l10batch0 := by
  apply History.verify_sound (p := prefix20p10u173) prefix20p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at173p20l10a18r65438 : Cell 173 802 20 10 18 false 65438 :=
  at173p20l10batch0Ok.1

theorem at173p20l10m18r65440 : Cell 173 802 20 10 18 true 65440 :=
  at173p20l10batch0Ok.2.1

theorem at173p20l10m18r65438 : Cell 173 802 20 10 18 true 65438 :=
  at173p20l10batch0Ok.2.2.1

theorem at173p20l10m18r65437 : Cell 173 802 20 10 18 true 65437 :=
  at173p20l10batch0Ok.2.2.2.1

theorem at173p20l10m18r65439 : Cell 173 802 20 10 18 true 65439 :=
  at173p20l10batch0Ok.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
