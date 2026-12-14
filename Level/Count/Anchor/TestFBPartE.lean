module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixH

/-! # The unmarked estimate at binary skip 157 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at157p3l10batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0d75⟩,
   ⟨17, false, 65448, [], 0x0c7b1b6d00001a6d0000196d0000186d0000176d0000166d0000156d0000146d0000136d0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p3l10batch0Ok : proved 157 802 3 10 at157p3l10batch0 := by
  apply History.verify_sound (p := prefix3p10u157) prefix3p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at157p3l10a18r65440 : Cell 157 802 3 10 18 false 65440 :=
  at157p3l10batch0Ok.1

theorem at157p3l10a18r65448 : Cell 157 802 3 10 18 false 65448 :=
  at157p3l10batch0Ok.2.1

private def at157p3l10batch1 : List Branch :=
  [⟨17, false, 65444, [], 0x0e79197800000e79000017760000167700001577000014750000136d0000⟩,
   ⟨17, false, 65442, [], 0x0f74⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p3l10batch1Ok : proved 157 802 3 10 at157p3l10batch1 := by
  apply History.verify_sound (p := prefix3p10u157) prefix3p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at157p3l10a18r65444 : Cell 157 802 3 10 18 false 65444 :=
  at157p3l10batch1Ok.1

theorem at157p3l10a18r65442 : Cell 157 802 3 10 18 false 65442 :=
  at157p3l10batch1Ok.2.1

private def at157p3l10batch2 : List Branch :=
  [⟨17, false, 65446, [], 0x0d7b1b7a00001a770000197900001879000017780000166d0000156d0000146d0000136d0000⟩,
   ⟨17, false, 65441, [], 0x0e75⟩,
   ⟨17, false, 65449, [], 0x0e75⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p3l10batch2Ok : proved 157 802 3 10 at157p3l10batch2 := by
  apply History.verify_sound (p := prefix3p10u157) prefix3p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at157p3l10a18r65446 : Cell 157 802 3 10 18 false 65446 :=
  at157p3l10batch2Ok.1

theorem at157p3l10a18r65441 : Cell 157 802 3 10 18 false 65441 :=
  at157p3l10batch2Ok.2.1

theorem at157p3l10a18r65449 : Cell 157 802 3 10 18 false 65449 :=
  at157p3l10batch2Ok.2.2.1

private def at157p3l10batch3 : List Branch :=
  [⟨17, false, 65445, [], 0x0e7a1a7900001978000018780000177600001678000015770000146d0000136d0000⟩,
   ⟨17, false, 65443, [], 0x0f77157500001476000013760000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p3l10batch3Ok : proved 157 802 3 10 at157p3l10batch3 := by
  apply History.verify_sound (p := prefix3p10u157) prefix3p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at157p3l10a18r65445 : Cell 157 802 3 10 18 false 65445 :=
  at157p3l10batch3Ok.1

theorem at157p3l10a18r65443 : Cell 157 802 3 10 18 false 65443 :=
  at157p3l10batch3Ok.2.1

private def at157p3l10batch4 : List Branch :=
  [⟨17, false, 65447, [], 0x0d7b1c7900000d7b00000e7a0000196d0000186d0000176d0000166d0000156d0000146d0000136d0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p3l10batch4Ok : proved 157 802 3 10 at157p3l10batch4 := by
  apply History.verify_sound (p := prefix3p10u157) prefix3p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at157p3l10a18r65447 : Cell 157 802 3 10 18 false 65447 :=
  at157p3l10batch4Ok.1

private def at157p3l10batch5 : List Branch :=
  [⟨17, true, 65448, [], 0x0c7c1e7800000c7c00000d7b00001b6d00001a6d0000196d0000186d0000176d0000166d0000156d0000146d0000136d0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p3l10batch5Ok : proved 157 802 3 10 at157p3l10batch5 := by
  apply History.verify_sound (p := prefix3p10u157) prefix3p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at157p3l10m18r65448 : Cell 157 802 3 10 18 true 65448 :=
  at157p3l10batch5Ok.1

private def at157p3l10batch6 : List Branch :=
  [⟨17, true, 65444, [], 0x0f7a1b7900000f7a000019780000187900001778000016770000157600001476000013750000⟩,
   ⟨17, true, 65442, [], 0x0f75⟩,
   ⟨17, true, 65450, [], 0x0e74⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p3l10batch6Ok : proved 157 802 3 10 at157p3l10batch6 := by
  apply History.verify_sound (p := prefix3p10u157) prefix3p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at157p3l10m18r65444 : Cell 157 802 3 10 18 true 65444 :=
  at157p3l10batch6Ok.1

theorem at157p3l10m18r65442 : Cell 157 802 3 10 18 true 65442 :=
  at157p3l10batch6Ok.2.1

theorem at157p3l10m18r65450 : Cell 157 802 3 10 18 true 65450 :=
  at157p3l10batch6Ok.2.2.1

private def at157p3l10batch7 : List Branch :=
  [⟨17, true, 65446, [], 0x0d7c1d7a00000d7c00000e7b00001a780000197900001879000017780000166d0000156d0000146d0000136d0000⟩,
   ⟨17, true, 65441, [], 0x0e75⟩,
   ⟨17, true, 65449, [], 0x0f76146d0000136d0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p3l10batch7Ok : proved 157 802 3 10 at157p3l10batch7 := by
  apply History.verify_sound (p := prefix3p10u157) prefix3p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at157p3l10m18r65446 : Cell 157 802 3 10 18 true 65446 :=
  at157p3l10batch7Ok.1

theorem at157p3l10m18r65441 : Cell 157 802 3 10 18 true 65441 :=
  at157p3l10batch7Ok.2.1

theorem at157p3l10m18r65449 : Cell 157 802 3 10 18 true 65449 :=
  at157p3l10batch7Ok.2.2.1

private def at157p3l10batch8 : List Branch :=
  [⟨17, true, 65445, [], 0x0e7b1c7a00000e7b00001a790000197800001877000017780000167700001574000014760000136d0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p3l10batch8Ok : proved 157 802 3 10 at157p3l10batch8 := by
  apply History.verify_sound (p := prefix3p10u157) prefix3p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at157p3l10m18r65445 : Cell 157 802 3 10 18 true 65445 :=
  at157p3l10batch8Ok.1

private def at157p3l10batch9 : List Branch :=
  [⟨17, true, 65443, [], 0x0f781777000016760000157700001474000013750000⟩,
   ⟨17, true, 65447, [], 0x0e7b1b7900001a7a0000197a0000186d0000176d0000166d0000156d0000146d0000136d0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p3l10batch9Ok : proved 157 802 3 10 at157p3l10batch9 := by
  apply History.verify_sound (p := prefix3p10u157) prefix3p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at157p3l10m18r65443 : Cell 157 802 3 10 18 true 65443 :=
  at157p3l10batch9Ok.1

theorem at157p3l10m18r65447 : Cell 157 802 3 10 18 true 65447 :=
  at157p3l10batch9Ok.2.1

end CollatzLocal.Narrow.TwinClaim
end
