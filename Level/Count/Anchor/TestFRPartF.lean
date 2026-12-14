module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixL

/-! # The unmarked estimate at binary skip 173 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at173p4l10batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0f7f⟩,
   ⟨17, false, 65432, [], 0x0e7e⟩,
   ⟨17, false, 65436, [], 0x0e811477000013770000⟩,
   ⟨17, false, 65434, [], 0x0d8013770000⟩,
   ⟨17, false, 65438, [], 0x0e81157700001477000013770000⟩,
   ⟨17, false, 65441, [], 0x0d7f⟩,
   ⟨17, false, 65433, [], 0x0e7f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p4l10batch0Ok : proved 173 802 4 10 at173p4l10batch0 := by
  apply History.verify_sound (p := prefix4p10u173) prefix4p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at173p4l10a18r65440 : Cell 173 802 4 10 18 false 65440 :=
  at173p4l10batch0Ok.1

theorem at173p4l10a18r65432 : Cell 173 802 4 10 18 false 65432 :=
  at173p4l10batch0Ok.2.1

theorem at173p4l10a18r65436 : Cell 173 802 4 10 18 false 65436 :=
  at173p4l10batch0Ok.2.2.1

theorem at173p4l10a18r65434 : Cell 173 802 4 10 18 false 65434 :=
  at173p4l10batch0Ok.2.2.2.1

theorem at173p4l10a18r65438 : Cell 173 802 4 10 18 false 65438 :=
  at173p4l10batch0Ok.2.2.2.2.1

theorem at173p4l10a18r65441 : Cell 173 802 4 10 18 false 65441 :=
  at173p4l10batch0Ok.2.2.2.2.2.1

theorem at173p4l10a18r65433 : Cell 173 802 4 10 18 false 65433 :=
  at173p4l10batch0Ok.2.2.2.2.2.2.1

private def at173p4l10batch1 : List Branch :=
  [⟨17, false, 65437, [], 0x0c83188000000d82000016770000157700001477000013770000⟩,
   ⟨17, false, 65435, [], 0x0e80147f000013770000⟩,
   ⟨17, false, 65431, [], 0x0d7e⟩,
   ⟨17, false, 65439, [], 0x0c8216770000157700001477000013770000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p4l10batch1Ok : proved 173 802 4 10 at173p4l10batch1 := by
  apply History.verify_sound (p := prefix4p10u173) prefix4p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at173p4l10a18r65437 : Cell 173 802 4 10 18 false 65437 :=
  at173p4l10batch1Ok.1

theorem at173p4l10a18r65435 : Cell 173 802 4 10 18 false 65435 :=
  at173p4l10batch1Ok.2.1

theorem at173p4l10a18r65431 : Cell 173 802 4 10 18 false 65431 :=
  at173p4l10batch1Ok.2.2.1

theorem at173p4l10a18r65439 : Cell 173 802 4 10 18 false 65439 :=
  at173p4l10batch1Ok.2.2.2.1

private def at173p4l10batch2 : List Branch :=
  [⟨17, true, 65440, [], 0x0e801477000013770000⟩,
   ⟨17, true, 65432, [], 0x0d7f⟩,
   ⟨17, true, 65436, [], 0x0e81157f00001480000013770000⟩,
   ⟨17, true, 65442, [], 0x0d7f⟩,
   ⟨17, true, 65426, [], 0x0b7f⟩,
   ⟨17, true, 65434, [], 0x0f7f⟩,
   ⟨17, true, 65438, [], 0x11811477000013770000⟩,
   ⟨17, true, 65441, [], 0x0d801477000013770000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p4l10batch2Ok : proved 173 802 4 10 at173p4l10batch2 := by
  apply History.verify_sound (p := prefix4p10u173) prefix4p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at173p4l10m18r65440 : Cell 173 802 4 10 18 true 65440 :=
  at173p4l10batch2Ok.1

theorem at173p4l10m18r65432 : Cell 173 802 4 10 18 true 65432 :=
  at173p4l10batch2Ok.2.1

theorem at173p4l10m18r65436 : Cell 173 802 4 10 18 true 65436 :=
  at173p4l10batch2Ok.2.2.1

theorem at173p4l10m18r65442 : Cell 173 802 4 10 18 true 65442 :=
  at173p4l10batch2Ok.2.2.2.1

theorem at173p4l10m18r65426 : Cell 173 802 4 10 18 true 65426 :=
  at173p4l10batch2Ok.2.2.2.2.1

theorem at173p4l10m18r65434 : Cell 173 802 4 10 18 true 65434 :=
  at173p4l10batch2Ok.2.2.2.2.2.1

theorem at173p4l10m18r65438 : Cell 173 802 4 10 18 true 65438 :=
  at173p4l10batch2Ok.2.2.2.2.2.2.1

theorem at173p4l10m18r65441 : Cell 173 802 4 10 18 true 65441 :=
  at173p4l10batch2Ok.2.2.2.2.2.2.2.1

private def at173p4l10batch3 : List Branch :=
  [⟨17, true, 65433, [], 0x0f7e⟩,
   ⟨17, true, 65437, [], 0x0c84197d00000d8300000d82000016770000157700001477000013770000⟩,
   ⟨17, true, 65435, [], 0x0f80137f0000⟩,
   ⟨17, true, 65431, [], 0x0d7f⟩,
   ⟨17, true, 65439, [], 0x0d8216770000157700001477000013770000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p4l10batch3Ok : proved 173 802 4 10 at173p4l10batch3 := by
  apply History.verify_sound (p := prefix4p10u173) prefix4p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at173p4l10m18r65433 : Cell 173 802 4 10 18 true 65433 :=
  at173p4l10batch3Ok.1

theorem at173p4l10m18r65437 : Cell 173 802 4 10 18 true 65437 :=
  at173p4l10batch3Ok.2.1

theorem at173p4l10m18r65435 : Cell 173 802 4 10 18 true 65435 :=
  at173p4l10batch3Ok.2.2.1

theorem at173p4l10m18r65431 : Cell 173 802 4 10 18 true 65431 :=
  at173p4l10batch3Ok.2.2.2.1

theorem at173p4l10m18r65439 : Cell 173 802 4 10 18 true 65439 :=
  at173p4l10batch3Ok.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
