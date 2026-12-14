module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixQ

/-! # The unmarked estimate at binary skip 173 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at173p5l10batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0e7f13770000⟩,
   ⟨17, false, 65432, [], 0x0d7f⟩,
   ⟨17, false, 65436, [], 0x0d8116770000157700001477000013770000⟩,
   ⟨17, false, 65434, [], 0x0e7f⟩,
   ⟨17, false, 65438, [], 0x0d8116770000157700001477000013770000⟩,
   ⟨17, false, 65441, [], 0x0e7e⟩,
   ⟨17, false, 65433, [], 0x0f7d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p5l10batch0Ok : proved 173 802 5 10 at173p5l10batch0 := by
  apply History.verify_sound (p := prefix5p10u173) prefix5p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at173p5l10a18r65440 : Cell 173 802 5 10 18 false 65440 :=
  at173p5l10batch0Ok.1

theorem at173p5l10a18r65432 : Cell 173 802 5 10 18 false 65432 :=
  at173p5l10batch0Ok.2.1

theorem at173p5l10a18r65436 : Cell 173 802 5 10 18 false 65436 :=
  at173p5l10batch0Ok.2.2.1

theorem at173p5l10a18r65434 : Cell 173 802 5 10 18 false 65434 :=
  at173p5l10batch0Ok.2.2.2.1

theorem at173p5l10a18r65438 : Cell 173 802 5 10 18 false 65438 :=
  at173p5l10batch0Ok.2.2.2.2.1

theorem at173p5l10a18r65441 : Cell 173 802 5 10 18 false 65441 :=
  at173p5l10batch0Ok.2.2.2.2.2.1

theorem at173p5l10a18r65433 : Cell 173 802 5 10 18 false 65433 :=
  at173p5l10batch0Ok.2.2.2.2.2.2.1

private def at173p5l10batch1 : List Branch :=
  [⟨17, false, 65437, [], 0x0d81157700001477000013770000⟩,
   ⟨17, false, 65435, [], 0x107f⟩,
   ⟨17, false, 65431, [], 0x0c7f⟩,
   ⟨17, false, 65439, [], 0x0e8013770000⟩,
   ⟨17, true, 65440, [], 0x0e8013770000⟩,
   ⟨17, true, 65432, [], 0x0e7e⟩,
   ⟨17, true, 65436, [], 0x0d82178000000e8100000e8100001477000013770000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p5l10batch1Ok : proved 173 802 5 10 at173p5l10batch1 := by
  apply History.verify_sound (p := prefix5p10u173) prefix5p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at173p5l10a18r65437 : Cell 173 802 5 10 18 false 65437 :=
  at173p5l10batch1Ok.1

theorem at173p5l10a18r65435 : Cell 173 802 5 10 18 false 65435 :=
  at173p5l10batch1Ok.2.1

theorem at173p5l10a18r65431 : Cell 173 802 5 10 18 false 65431 :=
  at173p5l10batch1Ok.2.2.1

theorem at173p5l10a18r65439 : Cell 173 802 5 10 18 false 65439 :=
  at173p5l10batch1Ok.2.2.2.1

theorem at173p5l10m18r65440 : Cell 173 802 5 10 18 true 65440 :=
  at173p5l10batch1Ok.2.2.2.2.1

theorem at173p5l10m18r65432 : Cell 173 802 5 10 18 true 65432 :=
  at173p5l10batch1Ok.2.2.2.2.2.1

theorem at173p5l10m18r65436 : Cell 173 802 5 10 18 true 65436 :=
  at173p5l10batch1Ok.2.2.2.2.2.2.1

private def at173p5l10batch2 : List Branch :=
  [⟨17, true, 65442, [], 0x0d7f⟩,
   ⟨17, true, 65426, [], 0x0e7a⟩,
   ⟨17, true, 65434, [], 0x0e8013770000⟩,
   ⟨17, true, 65438, [], 0x0c83187700001777000016770000157700001477000013770000⟩,
   ⟨17, true, 65441, [], 0x0e7f⟩,
   ⟨17, true, 65433, [], 0x0e7f⟩,
   ⟨17, true, 65437, [], 0x0f81157700001477000013770000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p5l10batch2Ok : proved 173 802 5 10 at173p5l10batch2 := by
  apply History.verify_sound (p := prefix5p10u173) prefix5p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at173p5l10m18r65442 : Cell 173 802 5 10 18 true 65442 :=
  at173p5l10batch2Ok.1

theorem at173p5l10m18r65426 : Cell 173 802 5 10 18 true 65426 :=
  at173p5l10batch2Ok.2.1

theorem at173p5l10m18r65434 : Cell 173 802 5 10 18 true 65434 :=
  at173p5l10batch2Ok.2.2.1

theorem at173p5l10m18r65438 : Cell 173 802 5 10 18 true 65438 :=
  at173p5l10batch2Ok.2.2.2.1

theorem at173p5l10m18r65441 : Cell 173 802 5 10 18 true 65441 :=
  at173p5l10batch2Ok.2.2.2.2.1

theorem at173p5l10m18r65433 : Cell 173 802 5 10 18 true 65433 :=
  at173p5l10batch2Ok.2.2.2.2.2.1

theorem at173p5l10m18r65437 : Cell 173 802 5 10 18 true 65437 :=
  at173p5l10batch2Ok.2.2.2.2.2.2.1

private def at173p5l10batch3 : List Branch :=
  [⟨17, true, 65435, [], 0x0f80147f000013770000⟩,
   ⟨17, true, 65431, [], 0x0d7e⟩,
   ⟨17, true, 65439, [], 0x0e81157700001477000013770000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at173p5l10batch3Ok : proved 173 802 5 10 at173p5l10batch3 := by
  apply History.verify_sound (p := prefix5p10u173) prefix5p10u173Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at173p5l10m18r65435 : Cell 173 802 5 10 18 true 65435 :=
  at173p5l10batch3Ok.1

theorem at173p5l10m18r65431 : Cell 173 802 5 10 18 true 65431 :=
  at173p5l10batch3Ok.2.1

theorem at173p5l10m18r65439 : Cell 173 802 5 10 18 true 65439 :=
  at173p5l10batch3Ok.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
