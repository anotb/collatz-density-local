module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixCD

/-! # The unmarked estimate at binary skip 117 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at117p32l10batch0 : List Branch :=
  [⟨16, true, 32695, [], 0x095b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p32l10batch0Ok : proved 117 644 32 10 at117p32l10batch0 := by
  apply History.verify_sound (p := prefix32p10u117) prefix32p10u117Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p32l10m17r32695 : Cell 117 644 32 10 17 true 32695 :=
  at117p32l10batch0Ok.1

private def at117p66l11batch0 : List Branch :=
  [⟨16, true, 32695, [], 0x095b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p66l11batch0Ok : proved 117 644 66 11 at117p66l11batch0 := by
  apply History.verify_sound (p := (warm 66 11 117)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p66l11m17r32695 : Cell 117 644 66 11 17 true 32695 :=
  at117p66l11batch0Ok.1

private def at117p134l12batch0 : List Branch :=
  [⟨16, true, 32695, [], 0x095c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p134l12batch0Ok : proved 117 644 134 12 at117p134l12batch0 := by
  apply History.verify_sound (p := (warm 134 12 117)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p134l12m17r32695 : Cell 117 644 134 12 17 true 32695 :=
  at117p134l12batch0Ok.1

private def at117p135l12batch0 : List Branch :=
  [⟨16, true, 32695, [], 0x095e14550000095e0000095d0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p135l12batch0Ok : proved 117 644 135 12 at117p135l12batch0 := by
  apply History.verify_sound (p := (warm 135 12 117)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p135l12m17r32695 : Cell 117 644 135 12 17 true 32695 :=
  at117p135l12batch0Ok.1

end CollatzLocal.Narrow.TwinClaim
end
