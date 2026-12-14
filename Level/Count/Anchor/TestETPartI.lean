module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixQ

/-! # The unmarked estimate at binary skip 149 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at149p5l10batch0 : List Branch :=
  [⟨17, false, 65448, [], 0x0e70⟩,
   ⟨17, false, 65452, [], 0x0e70⟩,
   ⟨17, false, 65450, [], 0x0e7216680000156800001468000013680000⟩,
   ⟨17, false, 65449, [], 0x0e711468000013680000⟩,
   ⟨17, false, 65453, [], 0x0d70⟩,
   ⟨17, false, 65451, [], 0x0e711468000013680000⟩,
   ⟨17, false, 65447, [], 0x0e6e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p5l10batch0Ok : proved 149 802 5 10 at149p5l10batch0 := by
  apply History.verify_sound (p := prefix5p10u149) prefix5p10u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at149p5l10a18r65448 : Cell 149 802 5 10 18 false 65448 :=
  at149p5l10batch0Ok.1

theorem at149p5l10a18r65452 : Cell 149 802 5 10 18 false 65452 :=
  at149p5l10batch0Ok.2.1

theorem at149p5l10a18r65450 : Cell 149 802 5 10 18 false 65450 :=
  at149p5l10batch0Ok.2.2.1

theorem at149p5l10a18r65449 : Cell 149 802 5 10 18 false 65449 :=
  at149p5l10batch0Ok.2.2.2.1

theorem at149p5l10a18r65453 : Cell 149 802 5 10 18 false 65453 :=
  at149p5l10batch0Ok.2.2.2.2.1

theorem at149p5l10a18r65451 : Cell 149 802 5 10 18 false 65451 :=
  at149p5l10batch0Ok.2.2.2.2.2.1

theorem at149p5l10a18r65447 : Cell 149 802 5 10 18 false 65447 :=
  at149p5l10batch0Ok.2.2.2.2.2.2.1

private def at149p5l10batch1 : List Branch :=
  [⟨17, true, 65448, [], 0x0c751a7000000d7400000d7300000d7300000e7200000e7100000e71000013680000⟩,
   ⟨17, true, 65452, [], 0x0f711468000013680000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p5l10batch1Ok : proved 149 802 5 10 at149p5l10batch1 := by
  apply History.verify_sound (p := prefix5p10u149) prefix5p10u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at149p5l10m18r65448 : Cell 149 802 5 10 18 true 65448 :=
  at149p5l10batch1Ok.1

theorem at149p5l10m18r65452 : Cell 149 802 5 10 18 true 65452 :=
  at149p5l10batch1Ok.2.1

private def at149p5l10batch2 : List Branch :=
  [⟨17, true, 65450, [], 0x0d751a7200000e7400000e7400000e73000016680000156800001468000013680000⟩,
   ⟨17, true, 65449, [], 0x0f72167100000f7200001468000013680000⟩,
   ⟨17, true, 65453, [], 0x0e7113680000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p5l10batch2Ok : proved 149 802 5 10 at149p5l10batch2 := by
  apply History.verify_sound (p := prefix5p10u149) prefix5p10u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at149p5l10m18r65450 : Cell 149 802 5 10 18 true 65450 :=
  at149p5l10batch2Ok.1

theorem at149p5l10m18r65449 : Cell 149 802 5 10 18 true 65449 :=
  at149p5l10batch2Ok.2.1

theorem at149p5l10m18r65453 : Cell 149 802 5 10 18 true 65453 :=
  at149p5l10batch2Ok.2.2.1

private def at149p5l10batch3 : List Branch :=
  [⟨17, true, 65451, [], 0x0e731768000016680000156800001468000013680000⟩,
   ⟨17, true, 65447, [], 0x0e70⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p5l10batch3Ok : proved 149 802 5 10 at149p5l10batch3 := by
  apply History.verify_sound (p := prefix5p10u149) prefix5p10u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at149p5l10m18r65451 : Cell 149 802 5 10 18 true 65451 :=
  at149p5l10batch3Ok.1

theorem at149p5l10m18r65447 : Cell 149 802 5 10 18 true 65447 :=
  at149p5l10batch3Ok.2.1

end CollatzLocal.Narrow.TwinClaim
end
