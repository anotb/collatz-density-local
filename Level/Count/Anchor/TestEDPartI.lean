module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixV
public import Level.Count.Angles.PrefixAA

/-! # The unmarked estimate at binary skip 133 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at133p6l10batch0 : List Branch :=
  [⟨17, false, 65459, [], 0x0c66⟩,
   ⟨17, true, 65460, [], 0x0e64⟩,
   ⟨17, true, 65458, [], 0x0d66⟩,
   ⟨17, true, 65457, [], 0x0e64⟩,
   ⟨17, true, 65459, [], 0x0e65⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at133p6l10batch0Ok : proved 133 802 6 10 at133p6l10batch0 := by
  apply History.verify_sound (p := prefix6p10u133) prefix6p10u133Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at133p6l10a18r65459 : Cell 133 802 6 10 18 false 65459 :=
  at133p6l10batch0Ok.1

theorem at133p6l10m18r65460 : Cell 133 802 6 10 18 true 65460 :=
  at133p6l10batch0Ok.2.1

theorem at133p6l10m18r65458 : Cell 133 802 6 10 18 true 65458 :=
  at133p6l10batch0Ok.2.2.1

theorem at133p6l10m18r65457 : Cell 133 802 6 10 18 true 65457 :=
  at133p6l10batch0Ok.2.2.2.1

theorem at133p6l10m18r65459 : Cell 133 802 6 10 18 true 65459 :=
  at133p6l10batch0Ok.2.2.2.2.1

private def at133p7l10batch0 : List Branch :=
  [⟨17, false, 65459, [], 0x0d64⟩,
   ⟨17, true, 65460, [], 0x0d66⟩,
   ⟨17, true, 65458, [], 0x0e64⟩,
   ⟨17, true, 65457, [], 0x0c66⟩,
   ⟨17, true, 65459, [], 0x0e65⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at133p7l10batch0Ok : proved 133 802 7 10 at133p7l10batch0 := by
  apply History.verify_sound (p := prefix7p10u133) prefix7p10u133Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at133p7l10a18r65459 : Cell 133 802 7 10 18 false 65459 :=
  at133p7l10batch0Ok.1

theorem at133p7l10m18r65460 : Cell 133 802 7 10 18 true 65460 :=
  at133p7l10batch0Ok.2.1

theorem at133p7l10m18r65458 : Cell 133 802 7 10 18 true 65458 :=
  at133p7l10batch0Ok.2.2.1

theorem at133p7l10m18r65457 : Cell 133 802 7 10 18 true 65457 :=
  at133p7l10batch0Ok.2.2.2.1

theorem at133p7l10m18r65459 : Cell 133 802 7 10 18 true 65459 :=
  at133p7l10batch0Ok.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
