module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixDL
public import Level.Count.Anchor.TestFRPartAA
public import Level.Count.Angles.PrefixDM
public import Level.Count.Angles.PrefixX

/-! # The unmarked estimate at binary skip 173 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at173p29l9batch0 : List Branch :=
  [⟨17, true, 65440, [], 0x0b7f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p29l9batch0Ok : proved 173 802 29 9 at173p29l9batch0 := by
  apply History.verify_sound (p := (warm 29 9 173)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at173p29l9m18r65440 : Cell 173 802 29 9 18 true 65440 :=
  at173p29l9batch0Ok.1

private def at173p14l8batch0 : List Branch :=
  [⟨17, true, 65438, [], 0x0e7c⟩,
   ⟨17, true, 65439, [], 0x0d7d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p14l8batch0Ok : proved 173 802 14 8 at173p14l8batch0 := by
  apply History.verify_sound (p := prefix14p8u173) prefix14p8u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at173p14l8m18r65438 : Cell 173 802 14 8 18 true 65438 :=
  at173p14l8batch0Ok.1

theorem at173p14l8m18r65439 : Cell 173 802 14 8 18 true 65439 :=
  at173p14l8batch0Ok.2.1

theorem at173p14l8m18r65440 : Cell 173 802 14 8 18 true 65440 :=
  (Cell.halves (i := 14) (l := 8) at173p28l9m18r65440 at173p29l9m18r65440)

private def at173p15l8batch0 : List Branch :=
  [⟨17, true, 65440, [], 0x0c7e⟩,
   ⟨17, true, 65438, [], 0x0c7e⟩,
   ⟨17, true, 65439, [], 0x0e7c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p15l8batch0Ok : proved 173 802 15 8 at173p15l8batch0 := by
  apply History.verify_sound (p := prefix15p8u173) prefix15p8u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at173p15l8m18r65440 : Cell 173 802 15 8 18 true 65440 :=
  at173p15l8batch0Ok.1

theorem at173p15l8m18r65438 : Cell 173 802 15 8 18 true 65438 :=
  at173p15l8batch0Ok.2.1

theorem at173p15l8m18r65439 : Cell 173 802 15 8 18 true 65439 :=
  at173p15l8batch0Ok.2.2.1

private def at173p7l7batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0c7d⟩,
   ⟨17, false, 65436, [], 0x0d7c⟩,
   ⟨17, false, 65434, [], 0x0c7b⟩,
   ⟨17, false, 65438, [], 0x0c7d⟩,
   ⟨17, false, 65441, [], 0x0c7d⟩,
   ⟨17, false, 65437, [], 0x0c7d⟩,
   ⟨17, false, 65435, [], 0x0c7d⟩,
   ⟨17, false, 65439, [], 0x0c7d⟩,
   ⟨17, true, 65436, [], 0x0d7d⟩,
   ⟨17, true, 65442, [], 0x0e7b⟩,
   ⟨17, true, 65441, [], 0x0e7c⟩,
   ⟨17, true, 65437, [], 0x0f7c⟩,
   ⟨17, true, 65435, [], 0x0d7c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p7l7batch0Ok : proved 173 802 7 7 at173p7l7batch0 := by
  apply History.verify_sound (p := prefix7p7u173) prefix7p7u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at173p7l7a18r65440 : Cell 173 802 7 7 18 false 65440 :=
  at173p7l7batch0Ok.1

theorem at173p7l7a18r65436 : Cell 173 802 7 7 18 false 65436 :=
  at173p7l7batch0Ok.2.1

theorem at173p7l7a18r65434 : Cell 173 802 7 7 18 false 65434 :=
  at173p7l7batch0Ok.2.2.1

theorem at173p7l7a18r65438 : Cell 173 802 7 7 18 false 65438 :=
  at173p7l7batch0Ok.2.2.2.1

theorem at173p7l7a18r65441 : Cell 173 802 7 7 18 false 65441 :=
  at173p7l7batch0Ok.2.2.2.2.1

theorem at173p7l7a18r65437 : Cell 173 802 7 7 18 false 65437 :=
  at173p7l7batch0Ok.2.2.2.2.2.1

theorem at173p7l7a18r65435 : Cell 173 802 7 7 18 false 65435 :=
  at173p7l7batch0Ok.2.2.2.2.2.2.1

theorem at173p7l7a18r65439 : Cell 173 802 7 7 18 false 65439 :=
  at173p7l7batch0Ok.2.2.2.2.2.2.2.1

theorem at173p7l7m18r65436 : Cell 173 802 7 7 18 true 65436 :=
  at173p7l7batch0Ok.2.2.2.2.2.2.2.2.1

theorem at173p7l7m18r65442 : Cell 173 802 7 7 18 true 65442 :=
  at173p7l7batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at173p7l7m18r65441 : Cell 173 802 7 7 18 true 65441 :=
  at173p7l7batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at173p7l7m18r65437 : Cell 173 802 7 7 18 true 65437 :=
  at173p7l7batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at173p7l7m18r65435 : Cell 173 802 7 7 18 true 65435 :=
  at173p7l7batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at173p7l7m18r65440 : Cell 173 802 7 7 18 true 65440 :=
  (Cell.halves (i := 7) (l := 7) at173p14l8m18r65440 at173p15l8m18r65440)

theorem at173p7l7m18r65438 : Cell 173 802 7 7 18 true 65438 :=
  (Cell.halves (i := 7) (l := 7) at173p14l8m18r65438 at173p15l8m18r65438)

theorem at173p7l7m18r65439 : Cell 173 802 7 7 18 true 65439 :=
  (Cell.halves (i := 7) (l := 7) at173p14l8m18r65439 at173p15l8m18r65439)

end CollatzLocal.Narrow.TwinClaim
end
