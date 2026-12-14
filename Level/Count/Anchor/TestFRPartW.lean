module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixDH
public import Level.Count.Angles.PrefixDI
public import Level.Count.Angles.PrefixDJ
public import Level.Count.Angles.PrefixDG
public import Level.Count.Angles.PrefixAM
public import Level.Count.Angles.PrefixAP

/-! # The unmarked estimate at binary skip 173 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at173p40l10batch0 : List Branch :=
  [⟨17, true, 65441, [], 0x0b7f⟩,
   ⟨17, true, 65439, [], 0x0c7f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p40l10batch0Ok : proved 173 802 40 10 at173p40l10batch0 := by
  apply History.verify_sound (p := prefix40p10u173) prefix40p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at173p40l10m18r65441 : Cell 173 802 40 10 18 true 65441 :=
  at173p40l10batch0Ok.1

theorem at173p40l10m18r65439 : Cell 173 802 40 10 18 true 65439 :=
  at173p40l10batch0Ok.2.1

private def at173p41l10batch0 : List Branch :=
  [⟨17, true, 65441, [], 0x0f7b⟩,
   ⟨17, true, 65439, [], 0x098419750000187500001775000016750000157500001475000013750000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p41l10batch0Ok : proved 173 802 41 10 at173p41l10batch0 := by
  apply History.verify_sound (p := prefix41p10u173) prefix41p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at173p41l10m18r65441 : Cell 173 802 41 10 18 true 65441 :=
  at173p41l10batch0Ok.1

theorem at173p41l10m18r65439 : Cell 173 802 41 10 18 true 65439 :=
  at173p41l10batch0Ok.2.1

private def at173p20l9batch0 : List Branch :=
  [⟨17, true, 65438, [], 0x0d7e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p20l9batch0Ok : proved 173 802 20 9 at173p20l9batch0 := by
  apply History.verify_sound (p := prefix20p9u173) prefix20p9u173Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at173p20l9m18r65438 : Cell 173 802 20 9 18 true 65438 :=
  at173p20l9batch0Ok.1

theorem at173p20l9m18r65441 : Cell 173 802 20 9 18 true 65441 :=
  (Cell.halves (i := 20) (l := 9) at173p40l10m18r65441 at173p41l10m18r65441)

theorem at173p20l9m18r65439 : Cell 173 802 20 9 18 true 65439 :=
  (Cell.halves (i := 20) (l := 9) at173p40l10m18r65439 at173p41l10m18r65439)

private def at173p21l9batch0 : List Branch :=
  [⟨17, true, 65438, [], 0x0e7d⟩,
   ⟨17, true, 65441, [], 0x0c7e⟩,
   ⟨17, true, 65439, [], 0x0d7e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p21l9batch0Ok : proved 173 802 21 9 at173p21l9batch0 := by
  apply History.verify_sound (p := prefix21p9u173) prefix21p9u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at173p21l9m18r65438 : Cell 173 802 21 9 18 true 65438 :=
  at173p21l9batch0Ok.1

theorem at173p21l9m18r65441 : Cell 173 802 21 9 18 true 65441 :=
  at173p21l9batch0Ok.2.1

theorem at173p21l9m18r65439 : Cell 173 802 21 9 18 true 65439 :=
  at173p21l9batch0Ok.2.2.1

private def at173p10l8batch0 : List Branch :=
  [⟨17, false, 65436, [], 0x0e7c⟩,
   ⟨17, false, 65438, [], 0x0c7e⟩,
   ⟨17, false, 65439, [], 0x0c7e⟩,
   ⟨17, true, 65440, [], 0x0e7d⟩,
   ⟨17, true, 65437, [], 0x0e7d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p10l8batch0Ok : proved 173 802 10 8 at173p10l8batch0 := by
  apply History.verify_sound (p := prefix10p8u173) prefix10p8u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at173p10l8a18r65436 : Cell 173 802 10 8 18 false 65436 :=
  at173p10l8batch0Ok.1

theorem at173p10l8a18r65438 : Cell 173 802 10 8 18 false 65438 :=
  at173p10l8batch0Ok.2.1

theorem at173p10l8a18r65439 : Cell 173 802 10 8 18 false 65439 :=
  at173p10l8batch0Ok.2.2.1

theorem at173p10l8m18r65440 : Cell 173 802 10 8 18 true 65440 :=
  at173p10l8batch0Ok.2.2.2.1

theorem at173p10l8m18r65437 : Cell 173 802 10 8 18 true 65437 :=
  at173p10l8batch0Ok.2.2.2.2.1

theorem at173p10l8m18r65438 : Cell 173 802 10 8 18 true 65438 :=
  (Cell.halves (i := 10) (l := 8) at173p20l9m18r65438 at173p21l9m18r65438)

theorem at173p10l8m18r65441 : Cell 173 802 10 8 18 true 65441 :=
  (Cell.halves (i := 10) (l := 8) at173p20l9m18r65441 at173p21l9m18r65441)

theorem at173p10l8m18r65439 : Cell 173 802 10 8 18 true 65439 :=
  (Cell.halves (i := 10) (l := 8) at173p20l9m18r65439 at173p21l9m18r65439)

private def at173p11l8batch0 : List Branch :=
  [⟨17, false, 65436, [], 0x0c7d⟩,
   ⟨17, false, 65438, [], 0x0d7d⟩,
   ⟨17, false, 65439, [], 0x0e7c⟩,
   ⟨17, true, 65440, [], 0x0d7e⟩,
   ⟨17, true, 65438, [], 0x0d7e⟩,
   ⟨17, true, 65441, [], 0x0c7e⟩,
   ⟨17, true, 65437, [], 0x0d7e⟩,
   ⟨17, true, 65439, [], 0x0d7e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p11l8batch0Ok : proved 173 802 11 8 at173p11l8batch0 := by
  apply History.verify_sound (p := prefix11p8u173) prefix11p8u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at173p11l8a18r65436 : Cell 173 802 11 8 18 false 65436 :=
  at173p11l8batch0Ok.1

theorem at173p11l8a18r65438 : Cell 173 802 11 8 18 false 65438 :=
  at173p11l8batch0Ok.2.1

theorem at173p11l8a18r65439 : Cell 173 802 11 8 18 false 65439 :=
  at173p11l8batch0Ok.2.2.1

theorem at173p11l8m18r65440 : Cell 173 802 11 8 18 true 65440 :=
  at173p11l8batch0Ok.2.2.2.1

theorem at173p11l8m18r65438 : Cell 173 802 11 8 18 true 65438 :=
  at173p11l8batch0Ok.2.2.2.2.1

theorem at173p11l8m18r65441 : Cell 173 802 11 8 18 true 65441 :=
  at173p11l8batch0Ok.2.2.2.2.2.1

theorem at173p11l8m18r65437 : Cell 173 802 11 8 18 true 65437 :=
  at173p11l8batch0Ok.2.2.2.2.2.2.1

theorem at173p11l8m18r65439 : Cell 173 802 11 8 18 true 65439 :=
  at173p11l8batch0Ok.2.2.2.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
