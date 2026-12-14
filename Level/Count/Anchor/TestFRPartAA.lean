module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixCM
public import Level.Count.Angles.PrefixCN
public import Level.Count.Angles.PrefixAV
public import Level.Count.Angles.PrefixS
public import Level.Count.Anchor.TestFRPartZ

/-! # The unmarked estimate at binary skip 173 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at173p26l9batch0 : List Branch :=
  [⟨17, false, 65437, [], 0x0a7f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p26l9batch0Ok : proved 173 802 26 9 at173p26l9batch0 := by
  apply History.verify_sound (p := prefix26p9u173) prefix26p9u173Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at173p26l9a18r65437 : Cell 173 802 26 9 18 false 65437 :=
  at173p26l9batch0Ok.1

private def at173p27l9batch0 : List Branch :=
  [⟨17, false, 65437, [], 0x0e7a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p27l9batch0Ok : proved 173 802 27 9 at173p27l9batch0 := by
  apply History.verify_sound (p := prefix27p9u173) prefix27p9u173Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at173p27l9a18r65437 : Cell 173 802 27 9 18 false 65437 :=
  at173p27l9batch0Ok.1

private def at173p13l8batch0 : List Branch :=
  [⟨17, false, 65438, [], 0x0d7c⟩,
   ⟨17, true, 65440, [], 0x0c7e⟩,
   ⟨17, true, 65436, [], 0x0c7d⟩,
   ⟨17, true, 65438, [], 0x0c7e⟩,
   ⟨17, true, 65439, [], 0x0c7e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p13l8batch0Ok : proved 173 802 13 8 at173p13l8batch0 := by
  apply History.verify_sound (p := prefix13p8u173) prefix13p8u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at173p13l8a18r65438 : Cell 173 802 13 8 18 false 65438 :=
  at173p13l8batch0Ok.1

theorem at173p13l8m18r65440 : Cell 173 802 13 8 18 true 65440 :=
  at173p13l8batch0Ok.2.1

theorem at173p13l8m18r65436 : Cell 173 802 13 8 18 true 65436 :=
  at173p13l8batch0Ok.2.2.1

theorem at173p13l8m18r65438 : Cell 173 802 13 8 18 true 65438 :=
  at173p13l8batch0Ok.2.2.2.1

theorem at173p13l8m18r65439 : Cell 173 802 13 8 18 true 65439 :=
  at173p13l8batch0Ok.2.2.2.2.1

theorem at173p13l8a18r65437 : Cell 173 802 13 8 18 false 65437 :=
  (Cell.halves (i := 13) (l := 8) at173p26l9a18r65437 at173p27l9a18r65437)

private def at173p6l7batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0e7c⟩,
   ⟨17, false, 65436, [], 0x0d7d⟩,
   ⟨17, false, 65434, [], 0x0c7d⟩,
   ⟨17, false, 65441, [], 0x0c7d⟩,
   ⟨17, false, 65435, [], 0x0e7b⟩,
   ⟨17, false, 65439, [], 0x0d7d⟩,
   ⟨17, true, 65442, [], 0x0d7d⟩,
   ⟨17, true, 65441, [], 0x0e7d⟩,
   ⟨17, true, 65437, [], 0x0f7d⟩,
   ⟨17, true, 65435, [], 0x0d7d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p6l7batch0Ok : proved 173 802 6 7 at173p6l7batch0 := by
  apply History.verify_sound (p := prefix6p7u173) prefix6p7u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at173p6l7a18r65440 : Cell 173 802 6 7 18 false 65440 :=
  at173p6l7batch0Ok.1

theorem at173p6l7a18r65436 : Cell 173 802 6 7 18 false 65436 :=
  at173p6l7batch0Ok.2.1

theorem at173p6l7a18r65434 : Cell 173 802 6 7 18 false 65434 :=
  at173p6l7batch0Ok.2.2.1

theorem at173p6l7a18r65441 : Cell 173 802 6 7 18 false 65441 :=
  at173p6l7batch0Ok.2.2.2.1

theorem at173p6l7a18r65435 : Cell 173 802 6 7 18 false 65435 :=
  at173p6l7batch0Ok.2.2.2.2.1

theorem at173p6l7a18r65439 : Cell 173 802 6 7 18 false 65439 :=
  at173p6l7batch0Ok.2.2.2.2.2.1

theorem at173p6l7m18r65442 : Cell 173 802 6 7 18 true 65442 :=
  at173p6l7batch0Ok.2.2.2.2.2.2.1

theorem at173p6l7m18r65441 : Cell 173 802 6 7 18 true 65441 :=
  at173p6l7batch0Ok.2.2.2.2.2.2.2.1

theorem at173p6l7m18r65437 : Cell 173 802 6 7 18 true 65437 :=
  at173p6l7batch0Ok.2.2.2.2.2.2.2.2.1

theorem at173p6l7m18r65435 : Cell 173 802 6 7 18 true 65435 :=
  at173p6l7batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at173p6l7a18r65438 : Cell 173 802 6 7 18 false 65438 :=
  (Cell.halves (i := 6) (l := 7) at173p12l8a18r65438 at173p13l8a18r65438)

theorem at173p6l7a18r65437 : Cell 173 802 6 7 18 false 65437 :=
  (Cell.halves (i := 6) (l := 7) at173p12l8a18r65437 at173p13l8a18r65437)

theorem at173p6l7m18r65440 : Cell 173 802 6 7 18 true 65440 :=
  (Cell.halves (i := 6) (l := 7) at173p12l8m18r65440 at173p13l8m18r65440)

theorem at173p6l7m18r65436 : Cell 173 802 6 7 18 true 65436 :=
  (Cell.halves (i := 6) (l := 7) at173p12l8m18r65436 at173p13l8m18r65436)

theorem at173p6l7m18r65438 : Cell 173 802 6 7 18 true 65438 :=
  (Cell.halves (i := 6) (l := 7) at173p12l8m18r65438 at173p13l8m18r65438)

theorem at173p6l7m18r65439 : Cell 173 802 6 7 18 true 65439 :=
  (Cell.halves (i := 6) (l := 7) at173p12l8m18r65439 at173p13l8m18r65439)

private def at173p28l9batch0 : List Branch :=
  [⟨17, true, 65440, [], 0x0e7b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p28l9batch0Ok : proved 173 802 28 9 at173p28l9batch0 := by
  apply History.verify_sound (p := (warm 28 9 173)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at173p28l9m18r65440 : Cell 173 802 28 9 18 true 65440 :=
  at173p28l9batch0Ok.1

end CollatzLocal.Narrow.TwinClaim
end
