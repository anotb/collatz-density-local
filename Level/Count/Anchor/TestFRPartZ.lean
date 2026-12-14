module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixDO
public import Level.Count.Angles.PrefixAT

/-! # The unmarked estimate at binary skip 173 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at173p48l10batch0 : List Branch :=
  [⟨17, true, 65436, [], 0x0b7f13750000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p48l10batch0Ok : proved 173 802 48 10 at173p48l10batch0 := by
  apply History.verify_sound (p := (warm 48 10 173)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at173p48l10m18r65436 : Cell 173 802 48 10 18 true 65436 :=
  at173p48l10batch0Ok.1

private def at173p49l10batch0 : List Branch :=
  [⟨17, true, 65436, [], 0x0b7f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p49l10batch0Ok : proved 173 802 49 10 at173p49l10batch0 := by
  apply History.verify_sound (p := (warm 49 10 173)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at173p49l10m18r65436 : Cell 173 802 49 10 18 true 65436 :=
  at173p49l10batch0Ok.1

private def at173p25l9batch0 : List Branch :=
  [⟨17, true, 65436, [], 0x0c7e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p25l9batch0Ok : proved 173 802 25 9 at173p25l9batch0 := by
  apply History.verify_sound (p := prefix25p9u173) prefix25p9u173Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at173p25l9m18r65436 : Cell 173 802 25 9 18 true 65436 :=
  at173p25l9batch0Ok.1

private def at173p12l8batch0 : List Branch :=
  [⟨17, false, 65438, [], 0x0c7e⟩,
   ⟨17, false, 65437, [], 0x0c7e⟩,
   ⟨17, true, 65440, [], 0x0d7d⟩,
   ⟨17, true, 65438, [], 0x0e7d⟩,
   ⟨17, true, 65439, [], 0x0e7d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p12l8batch0Ok : proved 173 802 12 8 at173p12l8batch0 := by
  apply History.verify_sound (p := prefix12p8u173) prefix12p8u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at173p12l8a18r65438 : Cell 173 802 12 8 18 false 65438 :=
  at173p12l8batch0Ok.1

theorem at173p12l8a18r65437 : Cell 173 802 12 8 18 false 65437 :=
  at173p12l8batch0Ok.2.1

theorem at173p12l8m18r65440 : Cell 173 802 12 8 18 true 65440 :=
  at173p12l8batch0Ok.2.2.1

theorem at173p12l8m18r65438 : Cell 173 802 12 8 18 true 65438 :=
  at173p12l8batch0Ok.2.2.2.1

theorem at173p12l8m18r65439 : Cell 173 802 12 8 18 true 65439 :=
  at173p12l8batch0Ok.2.2.2.2.1

theorem at173p12l8m18r65436 : Cell 173 802 12 8 18 true 65436 :=
  (Cell.halves (i := 12) (l := 8) (Cell.halves (i := 24) (l := 9) at173p48l10m18r65436 at173p49l10m18r65436) at173p25l9m18r65436)

end CollatzLocal.Narrow.TwinClaim
end
