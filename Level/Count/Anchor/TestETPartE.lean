module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixE

/-! # The unmarked estimate at binary skip 149 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at149p2l10batch0 : List Branch :=
  [⟨17, false, 65448, [], 0x0d74187100000e7300000e7300000f72000014710000136f0000⟩,
   ⟨17, false, 65452, [], 0x0e72156800001468000013680000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p2l10batch0Ok : proved 149 802 2 10 at149p2l10batch0 := by
  apply History.verify_sound (p := prefix2p10u149) prefix2p10u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at149p2l10a18r65448 : Cell 149 802 2 10 18 false 65448 :=
  at149p2l10batch0Ok.1

theorem at149p2l10a18r65452 : Cell 149 802 2 10 18 false 65452 :=
  at149p2l10batch0Ok.2.1

private def at149p2l10batch1 : List Branch :=
  [⟨17, false, 65450, [], 0x0e7419730000187200001773000016720000157000001468000013680000⟩,
   ⟨17, false, 65446, [], 0x0e70⟩,
   ⟨17, false, 65454, [], 0x0e6d⟩,
   ⟨17, false, 65449, [], 0x0e74187200001773000016720000157100001471000013700000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p2l10batch1Ok : proved 149 802 2 10 at149p2l10batch1 := by
  apply History.verify_sound (p := prefix2p10u149) prefix2p10u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at149p2l10a18r65450 : Cell 149 802 2 10 18 false 65450 :=
  at149p2l10batch1Ok.1

theorem at149p2l10a18r65446 : Cell 149 802 2 10 18 false 65446 :=
  at149p2l10batch1Ok.2.1

theorem at149p2l10a18r65454 : Cell 149 802 2 10 18 false 65454 :=
  at149p2l10batch1Ok.2.2.1

theorem at149p2l10a18r65449 : Cell 149 802 2 10 18 false 65449 :=
  at149p2l10batch1Ok.2.2.2.1

private def at149p2l10batch2 : List Branch :=
  [⟨17, false, 65445, [], 0x0c71146d00000d700000⟩,
   ⟨17, false, 65453, [], 0x0e6f⟩,
   ⟨17, false, 65451, [], 0x0e7419730000187300001768000016680000156800001468000013680000⟩,
   ⟨17, false, 65447, [], 0x0f70⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p2l10batch2Ok : proved 149 802 2 10 at149p2l10batch2 := by
  apply History.verify_sound (p := prefix2p10u149) prefix2p10u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at149p2l10a18r65445 : Cell 149 802 2 10 18 false 65445 :=
  at149p2l10batch2Ok.1

theorem at149p2l10a18r65453 : Cell 149 802 2 10 18 false 65453 :=
  at149p2l10batch2Ok.2.1

theorem at149p2l10a18r65451 : Cell 149 802 2 10 18 false 65451 :=
  at149p2l10batch2Ok.2.2.1

theorem at149p2l10a18r65447 : Cell 149 802 2 10 18 false 65447 :=
  at149p2l10batch2Ok.2.2.2.1

private def at149p2l10batch3 : List Branch :=
  [⟨17, true, 65448, [], 0x0e74187200000f7300000f730000157000001471000013700000⟩,
   ⟨17, true, 65452, [], 0x0e731768000016680000156800001468000013680000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p2l10batch3Ok : proved 149 802 2 10 at149p2l10batch3 := by
  apply History.verify_sound (p := prefix2p10u149) prefix2p10u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at149p2l10m18r65448 : Cell 149 802 2 10 18 true 65448 :=
  at149p2l10batch3Ok.1

theorem at149p2l10m18r65452 : Cell 149 802 2 10 18 true 65452 :=
  at149p2l10batch3Ok.2.1

private def at149p2l10batch4 : List Branch :=
  [⟨17, true, 65450, [], 0x0c781f7300000d7700000d7700000e7600000e7500000e75000019740000187200001773000016710000157200001471000013680000⟩,
   ⟨17, true, 65446, [], 0x0f6f⟩,
   ⟨17, true, 65454, [], 0x0d70⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p2l10batch4Ok : proved 149 802 2 10 at149p2l10batch4 := by
  apply History.verify_sound (p := prefix2p10u149) prefix2p10u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at149p2l10m18r65450 : Cell 149 802 2 10 18 true 65450 :=
  at149p2l10batch4Ok.1

theorem at149p2l10m18r65446 : Cell 149 802 2 10 18 true 65446 :=
  at149p2l10batch4Ok.2.1

theorem at149p2l10m18r65454 : Cell 149 802 2 10 18 true 65454 :=
  at149p2l10batch4Ok.2.2.1

private def at149p2l10batch5 : List Branch :=
  [⟨17, true, 65449, [], 0x0e751b7400000e7500001974000018720000177300001671000015710000146f000013710000⟩,
   ⟨17, true, 65445, [], 0x0e6f⟩,
   ⟨17, true, 65453, [], 0x0f70⟩,
   ⟨17, true, 65443, [], 0x0c70⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p2l10batch5Ok : proved 149 802 2 10 at149p2l10batch5 := by
  apply History.verify_sound (p := prefix2p10u149) prefix2p10u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at149p2l10m18r65449 : Cell 149 802 2 10 18 true 65449 :=
  at149p2l10batch5Ok.1

theorem at149p2l10m18r65445 : Cell 149 802 2 10 18 true 65445 :=
  at149p2l10batch5Ok.2.1

theorem at149p2l10m18r65453 : Cell 149 802 2 10 18 true 65453 :=
  at149p2l10batch5Ok.2.2.1

theorem at149p2l10m18r65443 : Cell 149 802 2 10 18 true 65443 :=
  at149p2l10batch5Ok.2.2.2.1

private def at149p2l10batch6 : List Branch :=
  [⟨17, true, 65451, [], 0x0e751a73000019740000187300001772000016680000156800001468000013680000⟩,
   ⟨17, true, 65447, [], 0x0e72156f00000f7100000f710000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p2l10batch6Ok : proved 149 802 2 10 at149p2l10batch6 := by
  apply History.verify_sound (p := prefix2p10u149) prefix2p10u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at149p2l10m18r65451 : Cell 149 802 2 10 18 true 65451 :=
  at149p2l10batch6Ok.1

theorem at149p2l10m18r65447 : Cell 149 802 2 10 18 true 65447 :=
  at149p2l10batch6Ok.2.1

end CollatzLocal.Narrow.TwinClaim
end
