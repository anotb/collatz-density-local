module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixV
public import Level.Count.Angles.PrefixAA

/-! # The unmarked estimate at binary skip 125 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at125p6l10batch0 : List Branch :=
  [⟨17, true, 65464, [], 0x0c61⟩,
   ⟨17, true, 65462, [], 0x0c61⟩,
   ⟨17, true, 65463, [], 0x0e5f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at125p6l10batch0Ok : proved 125 794 6 10 at125p6l10batch0 := by
  apply History.verify_sound (p := prefix6p10u125) prefix6p10u125Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at125p6l10m18r65464 : Cell 125 794 6 10 18 true 65464 :=
  at125p6l10batch0Ok.1

theorem at125p6l10m18r65462 : Cell 125 794 6 10 18 true 65462 :=
  at125p6l10batch0Ok.2.1

theorem at125p6l10m18r65463 : Cell 125 794 6 10 18 true 65463 :=
  at125p6l10batch0Ok.2.2.1

private def at125p7l10batch0 : List Branch :=
  [⟨17, true, 65464, [], 0x0c60⟩,
   ⟨17, true, 65462, [], 0x0c60⟩,
   ⟨17, true, 65463, [], 0x0c61⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at125p7l10batch0Ok : proved 125 794 7 10 at125p7l10batch0 := by
  apply History.verify_sound (p := prefix7p10u125) prefix7p10u125Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at125p7l10m18r65464 : Cell 125 794 7 10 18 true 65464 :=
  at125p7l10batch0Ok.1

theorem at125p7l10m18r65462 : Cell 125 794 7 10 18 true 65462 :=
  at125p7l10batch0Ok.2.1

theorem at125p7l10m18r65463 : Cell 125 794 7 10 18 true 65463 :=
  at125p7l10batch0Ok.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
