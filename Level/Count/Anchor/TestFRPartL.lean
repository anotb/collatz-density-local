module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBG
public import Level.Count.Angles.PrefixAR

/-! # The unmarked estimate at binary skip 173 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at173p10l10batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0f7e⟩,
   ⟨17, false, 65436, [], 0x0d8013760000⟩,
   ⟨17, false, 65442, [], 0x0c7e⟩,
   ⟨17, false, 65434, [], 0x0d7f⟩,
   ⟨17, false, 65438, [], 0x0d801476000013760000⟩,
   ⟨17, false, 65441, [], 0x0e7d⟩,
   ⟨17, false, 65437, [], 0x0d801476000013760000⟩,
   ⟨17, false, 65435, [], 0x0f7e⟩,
   ⟨17, false, 65439, [], 0x0e7f13760000⟩,
   ⟨17, true, 65440, [], 0x0f7f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p10l10batch0Ok : proved 173 802 10 10 at173p10l10batch0 := by
  apply History.verify_sound (p := prefix10p10u173) prefix10p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at173p10l10a18r65440 : Cell 173 802 10 10 18 false 65440 :=
  at173p10l10batch0Ok.1

theorem at173p10l10a18r65436 : Cell 173 802 10 10 18 false 65436 :=
  at173p10l10batch0Ok.2.1

theorem at173p10l10a18r65442 : Cell 173 802 10 10 18 false 65442 :=
  at173p10l10batch0Ok.2.2.1

theorem at173p10l10a18r65434 : Cell 173 802 10 10 18 false 65434 :=
  at173p10l10batch0Ok.2.2.2.1

theorem at173p10l10a18r65438 : Cell 173 802 10 10 18 false 65438 :=
  at173p10l10batch0Ok.2.2.2.2.1

theorem at173p10l10a18r65441 : Cell 173 802 10 10 18 false 65441 :=
  at173p10l10batch0Ok.2.2.2.2.2.1

theorem at173p10l10a18r65437 : Cell 173 802 10 10 18 false 65437 :=
  at173p10l10batch0Ok.2.2.2.2.2.2.1

theorem at173p10l10a18r65435 : Cell 173 802 10 10 18 false 65435 :=
  at173p10l10batch0Ok.2.2.2.2.2.2.2.1

theorem at173p10l10a18r65439 : Cell 173 802 10 10 18 false 65439 :=
  at173p10l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at173p10l10m18r65440 : Cell 173 802 10 10 18 true 65440 :=
  at173p10l10batch0Ok.2.2.2.2.2.2.2.2.2.1

private def at173p10l10batch1 : List Branch :=
  [⟨17, true, 65436, [], 0x0e8013760000⟩,
   ⟨17, true, 65434, [], 0x0e7e⟩,
   ⟨17, true, 65438, [], 0x0d81157600001476000013760000⟩,
   ⟨17, true, 65441, [], 0x0e7f⟩,
   ⟨17, true, 65433, [], 0x0d7f⟩,
   ⟨17, true, 65437, [], 0x0f8013760000⟩,
   ⟨17, true, 65435, [], 0x0e7f⟩,
   ⟨17, true, 65439, [], 0x0e801476000013760000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p10l10batch1Ok : proved 173 802 10 10 at173p10l10batch1 := by
  apply History.verify_sound (p := prefix10p10u173) prefix10p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at173p10l10m18r65436 : Cell 173 802 10 10 18 true 65436 :=
  at173p10l10batch1Ok.1

theorem at173p10l10m18r65434 : Cell 173 802 10 10 18 true 65434 :=
  at173p10l10batch1Ok.2.1

theorem at173p10l10m18r65438 : Cell 173 802 10 10 18 true 65438 :=
  at173p10l10batch1Ok.2.2.1

theorem at173p10l10m18r65441 : Cell 173 802 10 10 18 true 65441 :=
  at173p10l10batch1Ok.2.2.2.1

theorem at173p10l10m18r65433 : Cell 173 802 10 10 18 true 65433 :=
  at173p10l10batch1Ok.2.2.2.2.1

theorem at173p10l10m18r65437 : Cell 173 802 10 10 18 true 65437 :=
  at173p10l10batch1Ok.2.2.2.2.2.1

theorem at173p10l10m18r65435 : Cell 173 802 10 10 18 true 65435 :=
  at173p10l10batch1Ok.2.2.2.2.2.2.1

theorem at173p10l10m18r65439 : Cell 173 802 10 10 18 true 65439 :=
  at173p10l10batch1Ok.2.2.2.2.2.2.2.1

private def at173p11l10batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0d7f⟩,
   ⟨17, false, 65436, [], 0x0e7f⟩,
   ⟨17, false, 65442, [], 0x0c7f⟩,
   ⟨17, false, 65434, [], 0x0e7e⟩,
   ⟨17, false, 65438, [], 0x0d8013760000⟩,
   ⟨17, false, 65441, [], 0x0c7f⟩,
   ⟨17, false, 65437, [], 0x0f7f⟩,
   ⟨17, false, 65435, [], 0x0d7f⟩,
   ⟨17, false, 65439, [], 0x0e7f⟩,
   ⟨17, true, 65440, [], 0x0d801476000013760000⟩,
   ⟨17, true, 65436, [], 0x0d81157d00000e80000013760000⟩,
   ⟨17, true, 65434, [], 0x0d7f⟩,
   ⟨17, true, 65438, [], 0x0e8013760000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p11l10batch0Ok : proved 173 802 11 10 at173p11l10batch0 := by
  apply History.verify_sound (p := prefix11p10u173) prefix11p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at173p11l10a18r65440 : Cell 173 802 11 10 18 false 65440 :=
  at173p11l10batch0Ok.1

theorem at173p11l10a18r65436 : Cell 173 802 11 10 18 false 65436 :=
  at173p11l10batch0Ok.2.1

theorem at173p11l10a18r65442 : Cell 173 802 11 10 18 false 65442 :=
  at173p11l10batch0Ok.2.2.1

theorem at173p11l10a18r65434 : Cell 173 802 11 10 18 false 65434 :=
  at173p11l10batch0Ok.2.2.2.1

theorem at173p11l10a18r65438 : Cell 173 802 11 10 18 false 65438 :=
  at173p11l10batch0Ok.2.2.2.2.1

theorem at173p11l10a18r65441 : Cell 173 802 11 10 18 false 65441 :=
  at173p11l10batch0Ok.2.2.2.2.2.1

theorem at173p11l10a18r65437 : Cell 173 802 11 10 18 false 65437 :=
  at173p11l10batch0Ok.2.2.2.2.2.2.1

theorem at173p11l10a18r65435 : Cell 173 802 11 10 18 false 65435 :=
  at173p11l10batch0Ok.2.2.2.2.2.2.2.1

theorem at173p11l10a18r65439 : Cell 173 802 11 10 18 false 65439 :=
  at173p11l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at173p11l10m18r65440 : Cell 173 802 11 10 18 true 65440 :=
  at173p11l10batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at173p11l10m18r65436 : Cell 173 802 11 10 18 true 65436 :=
  at173p11l10batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at173p11l10m18r65434 : Cell 173 802 11 10 18 true 65434 :=
  at173p11l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at173p11l10m18r65438 : Cell 173 802 11 10 18 true 65438 :=
  at173p11l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

private def at173p11l10batch1 : List Branch :=
  [⟨17, true, 65441, [], 0x0e7f13760000⟩,
   ⟨17, true, 65433, [], 0x0d7e⟩,
   ⟨17, true, 65437, [], 0x0d81167f0000157600001476000013760000⟩,
   ⟨17, true, 65435, [], 0x0e7f13760000⟩,
   ⟨17, true, 65439, [], 0x0d81157600001476000013760000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p11l10batch1Ok : proved 173 802 11 10 at173p11l10batch1 := by
  apply History.verify_sound (p := prefix11p10u173) prefix11p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at173p11l10m18r65441 : Cell 173 802 11 10 18 true 65441 :=
  at173p11l10batch1Ok.1

theorem at173p11l10m18r65433 : Cell 173 802 11 10 18 true 65433 :=
  at173p11l10batch1Ok.2.1

theorem at173p11l10m18r65437 : Cell 173 802 11 10 18 true 65437 :=
  at173p11l10batch1Ok.2.2.1

theorem at173p11l10m18r65435 : Cell 173 802 11 10 18 true 65435 :=
  at173p11l10batch1Ok.2.2.2.1

theorem at173p11l10m18r65439 : Cell 173 802 11 10 18 true 65439 :=
  at173p11l10batch1Ok.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
