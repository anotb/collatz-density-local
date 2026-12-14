module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixV
public import Level.Count.Angles.PrefixAA

/-! # The unmarked estimate at binary skip 101 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at101p6l10batch0 : List Branch :=
  [⟨16, false, 32708, [], 0x0b50⟩,
   ⟨16, false, 32707, [], 0x0b50⟩,
   ⟨16, true, 32708, [], 0x0c51⟩,
   ⟨16, true, 32706, [], 0x0c50⟩,
   ⟨16, true, 32705, [], 0x0a51⟩,
   ⟨16, true, 32709, [], 0x0c51⟩,
   ⟨16, true, 32707, [], 0x0c51⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at101p6l10batch0Ok : proved 101 644 6 10 at101p6l10batch0 := by
  apply History.verify_sound (p := prefix6p10u101) prefix6p10u101Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at101p6l10a17r32708 : Cell 101 644 6 10 17 false 32708 :=
  at101p6l10batch0Ok.1

theorem at101p6l10a17r32707 : Cell 101 644 6 10 17 false 32707 :=
  at101p6l10batch0Ok.2.1

theorem at101p6l10m17r32708 : Cell 101 644 6 10 17 true 32708 :=
  at101p6l10batch0Ok.2.2.1

theorem at101p6l10m17r32706 : Cell 101 644 6 10 17 true 32706 :=
  at101p6l10batch0Ok.2.2.2.1

theorem at101p6l10m17r32705 : Cell 101 644 6 10 17 true 32705 :=
  at101p6l10batch0Ok.2.2.2.2.1

theorem at101p6l10m17r32709 : Cell 101 644 6 10 17 true 32709 :=
  at101p6l10batch0Ok.2.2.2.2.2.1

theorem at101p6l10m17r32707 : Cell 101 644 6 10 17 true 32707 :=
  at101p6l10batch0Ok.2.2.2.2.2.2.1

private def at101p7l10batch0 : List Branch :=
  [⟨16, false, 32708, [], 0x0b51⟩,
   ⟨16, false, 32707, [], 0x0a51⟩,
   ⟨16, true, 32708, [], 0x0c50⟩,
   ⟨16, true, 32706, [], 0x0b51⟩,
   ⟨16, true, 32705, [], 0x0a50⟩,
   ⟨16, true, 32709, [], 0x0c4e⟩,
   ⟨16, true, 32707, [], 0x0c50⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at101p7l10batch0Ok : proved 101 644 7 10 at101p7l10batch0 := by
  apply History.verify_sound (p := prefix7p10u101) prefix7p10u101Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at101p7l10a17r32708 : Cell 101 644 7 10 17 false 32708 :=
  at101p7l10batch0Ok.1

theorem at101p7l10a17r32707 : Cell 101 644 7 10 17 false 32707 :=
  at101p7l10batch0Ok.2.1

theorem at101p7l10m17r32708 : Cell 101 644 7 10 17 true 32708 :=
  at101p7l10batch0Ok.2.2.1

theorem at101p7l10m17r32706 : Cell 101 644 7 10 17 true 32706 :=
  at101p7l10batch0Ok.2.2.2.1

theorem at101p7l10m17r32705 : Cell 101 644 7 10 17 true 32705 :=
  at101p7l10batch0Ok.2.2.2.2.1

theorem at101p7l10m17r32709 : Cell 101 644 7 10 17 true 32709 :=
  at101p7l10batch0Ok.2.2.2.2.2.1

theorem at101p7l10m17r32707 : Cell 101 644 7 10 17 true 32707 :=
  at101p7l10batch0Ok.2.2.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
