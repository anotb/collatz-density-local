module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBN

/-! # The unmarked estimate at binary skip 117 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at117p30l11batch0 : List Branch :=
  [⟨16, true, 32699, [], 0x0c5c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p30l11batch0Ok : proved 117 644 30 11 at117p30l11batch0 := by
  apply History.verify_sound (p := (warm 30 11 117)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p30l11m17r32699 : Cell 117 644 30 11 17 true 32699 :=
  at117p30l11batch0Ok.1

private def at117p31l11batch0 : List Branch :=
  [⟨16, true, 32699, [], 0x0e59⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p31l11batch0Ok : proved 117 644 31 11 at117p31l11batch0 := by
  apply History.verify_sound (p := (warm 31 11 117)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p31l11m17r32699 : Cell 117 644 31 11 17 true 32699 :=
  at117p31l11batch0Ok.1

private def at117p15l10batch0 : List Branch :=
  [⟨16, false, 32700, [], 0x0c5b⟩,
   ⟨16, false, 32699, [], 0x0c5b⟩,
   ⟨16, true, 32700, [], 0x0d5b⟩,
   ⟨16, true, 32698, [], 0x0d5a⟩,
   ⟨16, true, 32701, [], 0x0d5b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p15l10batch0Ok : proved 117 644 15 10 at117p15l10batch0 := by
  apply History.verify_sound (p := prefix15p10u117) prefix15p10u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at117p15l10a17r32700 : Cell 117 644 15 10 17 false 32700 :=
  at117p15l10batch0Ok.1

theorem at117p15l10a17r32699 : Cell 117 644 15 10 17 false 32699 :=
  at117p15l10batch0Ok.2.1

theorem at117p15l10m17r32700 : Cell 117 644 15 10 17 true 32700 :=
  at117p15l10batch0Ok.2.2.1

theorem at117p15l10m17r32698 : Cell 117 644 15 10 17 true 32698 :=
  at117p15l10batch0Ok.2.2.2.1

theorem at117p15l10m17r32701 : Cell 117 644 15 10 17 true 32701 :=
  at117p15l10batch0Ok.2.2.2.2.1

theorem at117p15l10m17r32699 : Cell 117 644 15 10 17 true 32699 :=
  (Cell.halves (i := 15) (l := 10) at117p30l11m17r32699 at117p31l11m17r32699)

end CollatzLocal.Narrow.TwinClaim
end
