module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAA

/-! # The unmarked estimate at binary skip 157 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at157p7l10batch0 : List Branch :=
  [⟨17, false, 65448, [], 0x0e76136c0000⟩,
   ⟨17, false, 65444, [], 0x0d79187500000d7800000e7700000e7700000e7600000e760000⟩,
   ⟨17, false, 65442, [], 0x0d75⟩,
   ⟨17, false, 65450, [], 0x0e71⟩,
   ⟨17, false, 65446, [], 0x0e7817770000166c0000156c0000146c0000136c0000⟩,
   ⟨17, false, 65441, [], 0x0c75⟩,
   ⟨17, false, 65449, [], 0x0d75⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p7l10batch0Ok : proved 157 802 7 10 at157p7l10batch0 := by
  apply History.verify_sound (p := prefix7p10u157) prefix7p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at157p7l10a18r65448 : Cell 157 802 7 10 18 false 65448 :=
  at157p7l10batch0Ok.1

theorem at157p7l10a18r65444 : Cell 157 802 7 10 18 false 65444 :=
  at157p7l10batch0Ok.2.1

theorem at157p7l10a18r65442 : Cell 157 802 7 10 18 false 65442 :=
  at157p7l10batch0Ok.2.2.1

theorem at157p7l10a18r65450 : Cell 157 802 7 10 18 false 65450 :=
  at157p7l10batch0Ok.2.2.2.1

theorem at157p7l10a18r65446 : Cell 157 802 7 10 18 false 65446 :=
  at157p7l10batch0Ok.2.2.2.2.1

theorem at157p7l10a18r65441 : Cell 157 802 7 10 18 false 65441 :=
  at157p7l10batch0Ok.2.2.2.2.2.1

theorem at157p7l10a18r65449 : Cell 157 802 7 10 18 false 65449 :=
  at157p7l10batch0Ok.2.2.2.2.2.2.1

private def at157p7l10batch1 : List Branch :=
  [⟨17, false, 65445, [], 0x0d79187600000e7800000e7800000f77000014760000136c0000⟩,
   ⟨17, false, 65443, [], 0x0e74⟩,
   ⟨17, false, 65447, [], 0x0e78176c0000166c0000156c0000146c0000136c0000⟩,
   ⟨17, false, 65439, [], 0x0c72⟩,
   ⟨17, true, 65440, [], 0x0c75⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p7l10batch1Ok : proved 157 802 7 10 at157p7l10batch1 := by
  apply History.verify_sound (p := prefix7p10u157) prefix7p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at157p7l10a18r65445 : Cell 157 802 7 10 18 false 65445 :=
  at157p7l10batch1Ok.1

theorem at157p7l10a18r65443 : Cell 157 802 7 10 18 false 65443 :=
  at157p7l10batch1Ok.2.1

theorem at157p7l10a18r65447 : Cell 157 802 7 10 18 false 65447 :=
  at157p7l10batch1Ok.2.2.1

theorem at157p7l10a18r65439 : Cell 157 802 7 10 18 false 65439 :=
  at157p7l10batch1Ok.2.2.2.1

theorem at157p7l10m18r65440 : Cell 157 802 7 10 18 true 65440 :=
  at157p7l10batch1Ok.2.2.2.2.1

private def at157p7l10batch2 : List Branch :=
  [⟨17, true, 65448, [], 0x0d7a1a6c0000196c0000186c0000176c0000166c0000156c0000146c0000136c0000⟩,
   ⟨17, true, 65444, [], 0x0f77157400001476000013750000⟩,
   ⟨17, true, 65436, [], 0x0b74⟩,
   ⟨17, true, 65442, [], 0x0f73⟩,
   ⟨17, true, 65450, [], 0x0e74⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p7l10batch2Ok : proved 157 802 7 10 at157p7l10batch2 := by
  apply History.verify_sound (p := prefix7p10u157) prefix7p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at157p7l10m18r65448 : Cell 157 802 7 10 18 true 65448 :=
  at157p7l10batch2Ok.1

theorem at157p7l10m18r65444 : Cell 157 802 7 10 18 true 65444 :=
  at157p7l10batch2Ok.2.1

theorem at157p7l10m18r65436 : Cell 157 802 7 10 18 true 65436 :=
  at157p7l10batch2Ok.2.2.1

theorem at157p7l10m18r65442 : Cell 157 802 7 10 18 true 65442 :=
  at157p7l10batch2Ok.2.2.2.1

theorem at157p7l10m18r65450 : Cell 157 802 7 10 18 true 65450 :=
  at157p7l10batch2Ok.2.2.2.2.1

private def at157p7l10batch3 : List Branch :=
  [⟨17, true, 65446, [], 0x0e7a1a7900001979000018780000177700001675000015770000146c0000136c0000⟩,
   ⟨17, true, 65438, [], 0x0b75⟩,
   ⟨17, true, 65441, [], 0x0d75⟩,
   ⟨17, true, 65449, [], 0x0f75⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p7l10batch3Ok : proved 157 802 7 10 at157p7l10batch3 := by
  apply History.verify_sound (p := prefix7p10u157) prefix7p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at157p7l10m18r65446 : Cell 157 802 7 10 18 true 65446 :=
  at157p7l10batch3Ok.1

theorem at157p7l10m18r65438 : Cell 157 802 7 10 18 true 65438 :=
  at157p7l10batch3Ok.2.1

theorem at157p7l10m18r65441 : Cell 157 802 7 10 18 true 65441 :=
  at157p7l10batch3Ok.2.2.1

theorem at157p7l10m18r65449 : Cell 157 802 7 10 18 true 65449 :=
  at157p7l10batch3Ok.2.2.2.1

private def at157p7l10batch4 : List Branch :=
  [⟨17, true, 65445, [], 0x0e7a197800000e7900001777000016770000157600001473000013750000⟩,
   ⟨17, true, 65443, [], 0x0f75⟩,
   ⟨17, true, 65451, [], 0x0c75⟩,
   ⟨17, true, 65447, [], 0x0f79197800000f790000176c0000166c0000156c0000146c0000136c0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p7l10batch4Ok : proved 157 802 7 10 at157p7l10batch4 := by
  apply History.verify_sound (p := prefix7p10u157) prefix7p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at157p7l10m18r65445 : Cell 157 802 7 10 18 true 65445 :=
  at157p7l10batch4Ok.1

theorem at157p7l10m18r65443 : Cell 157 802 7 10 18 true 65443 :=
  at157p7l10batch4Ok.2.1

theorem at157p7l10m18r65451 : Cell 157 802 7 10 18 true 65451 :=
  at157p7l10batch4Ok.2.2.1

theorem at157p7l10m18r65447 : Cell 157 802 7 10 18 true 65447 :=
  at157p7l10batch4Ok.2.2.2.1

private def at157p7l10batch5 : List Branch :=
  [⟨17, true, 65439, [], 0x0c75⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p7l10batch5Ok : proved 157 802 7 10 at157p7l10batch5 := by
  apply History.verify_sound (p := prefix7p10u157) prefix7p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at157p7l10m18r65439 : Cell 157 802 7 10 18 true 65439 :=
  at157p7l10batch5Ok.1

end CollatzLocal.Narrow.TwinClaim
end
