module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixCD
public import Level.Count.Angles.PrefixCE
public import Level.Count.Angles.PrefixCG
public import Level.Count.Angles.PrefixDQ
public import Level.Count.Angles.PrefixDR
public import Level.Count.Angles.PrefixBQ
public import Level.Count.Angles.PrefixAD
public import Level.Count.Angles.PrefixAH

/-! # The unmarked estimate at binary skip 173 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at173p32l10batch0 : List Branch :=
  [⟨17, false, 65437, [], 0x0e7c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p32l10batch0Ok : proved 173 802 32 10 at173p32l10batch0 := by
  apply History.verify_sound (p := prefix32p10u173) prefix32p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at173p32l10a18r65437 : Cell 173 802 32 10 18 false 65437 :=
  at173p32l10batch0Ok.1

private def at173p33l10batch0 : List Branch :=
  [⟨17, false, 65437, [], 0x0c7f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p33l10batch0Ok : proved 173 802 33 10 at173p33l10batch0 := by
  apply History.verify_sound (p := prefix33p10u173) prefix33p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at173p33l10a18r65437 : Cell 173 802 33 10 18 false 65437 :=
  at173p33l10batch0Ok.1

private def at173p16l9batch0 : List Branch :=
  [⟨17, false, 65439, [], 0x0d7d⟩,
   ⟨17, true, 65440, [], 0x0d7e⟩,
   ⟨17, true, 65438, [], 0x0e7e⟩,
   ⟨17, true, 65437, [], 0x0c7f⟩,
   ⟨17, true, 65439, [], 0x0d7f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p16l9batch0Ok : proved 173 802 16 9 at173p16l9batch0 := by
  apply History.verify_sound (p := prefix16p9u173) prefix16p9u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at173p16l9a18r65439 : Cell 173 802 16 9 18 false 65439 :=
  at173p16l9batch0Ok.1

theorem at173p16l9m18r65440 : Cell 173 802 16 9 18 true 65440 :=
  at173p16l9batch0Ok.2.1

theorem at173p16l9m18r65438 : Cell 173 802 16 9 18 true 65438 :=
  at173p16l9batch0Ok.2.2.1

theorem at173p16l9m18r65437 : Cell 173 802 16 9 18 true 65437 :=
  at173p16l9batch0Ok.2.2.2.1

theorem at173p16l9m18r65439 : Cell 173 802 16 9 18 true 65439 :=
  at173p16l9batch0Ok.2.2.2.2.1

theorem at173p16l9a18r65437 : Cell 173 802 16 9 18 false 65437 :=
  (Cell.halves (i := 16) (l := 9) at173p32l10a18r65437 at173p33l10a18r65437)

private def at173p34l10batch0 : List Branch :=
  [⟨17, true, 65440, [], 0x0c7f⟩,
   ⟨17, true, 65438, [], 0x0c7f⟩,
   ⟨17, true, 65437, [], 0x0b81157500001475000013750000⟩,
   ⟨17, true, 65439, [], 0x0f7d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p34l10batch0Ok : proved 173 802 34 10 at173p34l10batch0 := by
  apply History.verify_sound (p := prefix34p10u173) prefix34p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at173p34l10m18r65440 : Cell 173 802 34 10 18 true 65440 :=
  at173p34l10batch0Ok.1

theorem at173p34l10m18r65438 : Cell 173 802 34 10 18 true 65438 :=
  at173p34l10batch0Ok.2.1

theorem at173p34l10m18r65437 : Cell 173 802 34 10 18 true 65437 :=
  at173p34l10batch0Ok.2.2.1

theorem at173p34l10m18r65439 : Cell 173 802 34 10 18 true 65439 :=
  at173p34l10batch0Ok.2.2.2.1

private def at173p35l10batch0 : List Branch :=
  [⟨17, true, 65440, [], 0x0b81157500001475000013750000⟩,
   ⟨17, true, 65438, [], 0x0c7f13750000⟩,
   ⟨17, true, 65437, [], 0x0c7f⟩,
   ⟨17, true, 65439, [], 0x0c7f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p35l10batch0Ok : proved 173 802 35 10 at173p35l10batch0 := by
  apply History.verify_sound (p := prefix35p10u173) prefix35p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at173p35l10m18r65440 : Cell 173 802 35 10 18 true 65440 :=
  at173p35l10batch0Ok.1

theorem at173p35l10m18r65438 : Cell 173 802 35 10 18 true 65438 :=
  at173p35l10batch0Ok.2.1

theorem at173p35l10m18r65437 : Cell 173 802 35 10 18 true 65437 :=
  at173p35l10batch0Ok.2.2.1

theorem at173p35l10m18r65439 : Cell 173 802 35 10 18 true 65439 :=
  at173p35l10batch0Ok.2.2.2.1

private def at173p17l9batch0 : List Branch :=
  [⟨17, false, 65437, [], 0x0c7e⟩,
   ⟨17, false, 65439, [], 0x0c7e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p17l9batch0Ok : proved 173 802 17 9 at173p17l9batch0 := by
  apply History.verify_sound (p := prefix17p9u173) prefix17p9u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at173p17l9a18r65437 : Cell 173 802 17 9 18 false 65437 :=
  at173p17l9batch0Ok.1

theorem at173p17l9a18r65439 : Cell 173 802 17 9 18 false 65439 :=
  at173p17l9batch0Ok.2.1

theorem at173p17l9m18r65440 : Cell 173 802 17 9 18 true 65440 :=
  (Cell.halves (i := 17) (l := 9) at173p34l10m18r65440 at173p35l10m18r65440)

theorem at173p17l9m18r65438 : Cell 173 802 17 9 18 true 65438 :=
  (Cell.halves (i := 17) (l := 9) at173p34l10m18r65438 at173p35l10m18r65438)

theorem at173p17l9m18r65437 : Cell 173 802 17 9 18 true 65437 :=
  (Cell.halves (i := 17) (l := 9) at173p34l10m18r65437 at173p35l10m18r65437)

theorem at173p17l9m18r65439 : Cell 173 802 17 9 18 true 65439 :=
  (Cell.halves (i := 17) (l := 9) at173p34l10m18r65439 at173p35l10m18r65439)

private def at173p8l8batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0d7e⟩,
   ⟨17, false, 65436, [], 0x0e7d⟩,
   ⟨17, false, 65438, [], 0x0d7e⟩,
   ⟨17, true, 65436, [], 0x0f7d⟩,
   ⟨17, true, 65442, [], 0x0e7c⟩,
   ⟨17, true, 65441, [], 0x0e7d⟩,
   ⟨17, true, 65435, [], 0x0d7e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p8l8batch0Ok : proved 173 802 8 8 at173p8l8batch0 := by
  apply History.verify_sound (p := prefix8p8u173) prefix8p8u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at173p8l8a18r65440 : Cell 173 802 8 8 18 false 65440 :=
  at173p8l8batch0Ok.1

theorem at173p8l8a18r65436 : Cell 173 802 8 8 18 false 65436 :=
  at173p8l8batch0Ok.2.1

theorem at173p8l8a18r65438 : Cell 173 802 8 8 18 false 65438 :=
  at173p8l8batch0Ok.2.2.1

theorem at173p8l8m18r65436 : Cell 173 802 8 8 18 true 65436 :=
  at173p8l8batch0Ok.2.2.2.1

theorem at173p8l8m18r65442 : Cell 173 802 8 8 18 true 65442 :=
  at173p8l8batch0Ok.2.2.2.2.1

theorem at173p8l8m18r65441 : Cell 173 802 8 8 18 true 65441 :=
  at173p8l8batch0Ok.2.2.2.2.2.1

theorem at173p8l8m18r65435 : Cell 173 802 8 8 18 true 65435 :=
  at173p8l8batch0Ok.2.2.2.2.2.2.1

theorem at173p8l8a18r65437 : Cell 173 802 8 8 18 false 65437 :=
  (Cell.halves (i := 8) (l := 8) at173p16l9a18r65437 at173p17l9a18r65437)

theorem at173p8l8a18r65439 : Cell 173 802 8 8 18 false 65439 :=
  (Cell.halves (i := 8) (l := 8) at173p16l9a18r65439 at173p17l9a18r65439)

theorem at173p8l8m18r65440 : Cell 173 802 8 8 18 true 65440 :=
  (Cell.halves (i := 8) (l := 8) at173p16l9m18r65440 at173p17l9m18r65440)

theorem at173p8l8m18r65438 : Cell 173 802 8 8 18 true 65438 :=
  (Cell.halves (i := 8) (l := 8) at173p16l9m18r65438 at173p17l9m18r65438)

theorem at173p8l8m18r65437 : Cell 173 802 8 8 18 true 65437 :=
  (Cell.halves (i := 8) (l := 8) at173p16l9m18r65437 at173p17l9m18r65437)

theorem at173p8l8m18r65439 : Cell 173 802 8 8 18 true 65439 :=
  (Cell.halves (i := 8) (l := 8) at173p16l9m18r65439 at173p17l9m18r65439)

private def at173p9l8batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0d7d⟩,
   ⟨17, false, 65436, [], 0x0c7e⟩,
   ⟨17, false, 65438, [], 0x0e7d⟩,
   ⟨17, false, 65437, [], 0x0e7d⟩,
   ⟨17, false, 65439, [], 0x0e7d⟩,
   ⟨17, true, 65440, [], 0x0e7e⟩,
   ⟨17, true, 65436, [], 0x0d7e⟩,
   ⟨17, true, 65442, [], 0x0c7e⟩,
   ⟨17, true, 65438, [], 0x0e7e⟩,
   ⟨17, true, 65441, [], 0x0d7e⟩,
   ⟨17, true, 65437, [], 0x0e7e⟩,
   ⟨17, true, 65435, [], 0x0e7c⟩,
   ⟨17, true, 65439, [], 0x0e7e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p9l8batch0Ok : proved 173 802 9 8 at173p9l8batch0 := by
  apply History.verify_sound (p := prefix9p8u173) prefix9p8u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at173p9l8a18r65440 : Cell 173 802 9 8 18 false 65440 :=
  at173p9l8batch0Ok.1

theorem at173p9l8a18r65436 : Cell 173 802 9 8 18 false 65436 :=
  at173p9l8batch0Ok.2.1

theorem at173p9l8a18r65438 : Cell 173 802 9 8 18 false 65438 :=
  at173p9l8batch0Ok.2.2.1

theorem at173p9l8a18r65437 : Cell 173 802 9 8 18 false 65437 :=
  at173p9l8batch0Ok.2.2.2.1

theorem at173p9l8a18r65439 : Cell 173 802 9 8 18 false 65439 :=
  at173p9l8batch0Ok.2.2.2.2.1

theorem at173p9l8m18r65440 : Cell 173 802 9 8 18 true 65440 :=
  at173p9l8batch0Ok.2.2.2.2.2.1

theorem at173p9l8m18r65436 : Cell 173 802 9 8 18 true 65436 :=
  at173p9l8batch0Ok.2.2.2.2.2.2.1

theorem at173p9l8m18r65442 : Cell 173 802 9 8 18 true 65442 :=
  at173p9l8batch0Ok.2.2.2.2.2.2.2.1

theorem at173p9l8m18r65438 : Cell 173 802 9 8 18 true 65438 :=
  at173p9l8batch0Ok.2.2.2.2.2.2.2.2.1

theorem at173p9l8m18r65441 : Cell 173 802 9 8 18 true 65441 :=
  at173p9l8batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at173p9l8m18r65437 : Cell 173 802 9 8 18 true 65437 :=
  at173p9l8batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at173p9l8m18r65435 : Cell 173 802 9 8 18 true 65435 :=
  at173p9l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at173p9l8m18r65439 : Cell 173 802 9 8 18 true 65439 :=
  at173p9l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
