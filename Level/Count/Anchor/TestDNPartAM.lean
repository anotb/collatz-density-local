module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixCL

/-! # The unmarked estimate at binary skip 117 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at117p96l12batch0 : List Branch :=
  [⟨16, true, 32700, [], 0x0b5d12530000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p96l12batch0Ok : proved 117 644 96 12 at117p96l12batch0 := by
  apply History.verify_sound (p := (warm 96 12 117)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p96l12m17r32700 : Cell 117 644 96 12 17 true 32700 :=
  at117p96l12batch0Ok.1

private def at117p97l12batch0 : List Branch :=
  [⟨16, true, 32700, [], 0x0a5d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p97l12batch0Ok : proved 117 644 97 12 at117p97l12batch0 := by
  apply History.verify_sound (p := (warm 97 12 117)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p97l12m17r32700 : Cell 117 644 97 12 17 true 32700 :=
  at117p97l12batch0Ok.1

private def at117p49l11batch0 : List Branch :=
  [⟨16, true, 32700, [], 0x0b5c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p49l11batch0Ok : proved 117 644 49 11 at117p49l11batch0 := by
  apply History.verify_sound (p := (warm 49 11 117)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p49l11m17r32700 : Cell 117 644 49 11 17 true 32700 :=
  at117p49l11batch0Ok.1

private def at117p25l10batch0 : List Branch :=
  [⟨16, true, 32700, [], 0x0c5b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p25l10batch0Ok : proved 117 644 25 10 at117p25l10batch0 := by
  apply History.verify_sound (p := prefix25p10u117) prefix25p10u117Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p25l10m17r32700 : Cell 117 644 25 10 17 true 32700 :=
  at117p25l10batch0Ok.1

end CollatzLocal.Narrow.TwinClaim
end
