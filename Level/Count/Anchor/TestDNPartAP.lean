module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixCO
public import Level.Count.Angles.PrefixAY
public import Level.Count.Angles.PrefixCP
public import Level.Count.Angles.PrefixCQ
public import Level.Count.Angles.PrefixAZ

/-! # The unmarked estimate at binary skip 117 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at117p28l10batch0 : List Branch :=
  [⟨16, true, 32697, [], 0x0a5b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p28l10batch0Ok : proved 117 644 28 10 at117p28l10batch0 := by
  apply History.verify_sound (p := prefix28p10u117) prefix28p10u117Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p28l10m17r32697 : Cell 117 644 28 10 17 true 32697 :=
  at117p28l10batch0Ok.1

private def at117p58l11batch0 : List Branch :=
  [⟨16, true, 32697, [], 0x0d57⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p58l11batch0Ok : proved 117 644 58 11 at117p58l11batch0 := by
  apply History.verify_sound (p := (warm 58 11 117)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p58l11m17r32697 : Cell 117 644 58 11 17 true 32697 :=
  at117p58l11batch0Ok.1

private def at117p59l11batch0 : List Branch :=
  [⟨16, true, 32697, [], 0x0a5b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p59l11batch0Ok : proved 117 644 59 11 at117p59l11batch0 := by
  apply History.verify_sound (p := (warm 59 11 117)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p59l11m17r32697 : Cell 117 644 59 11 17 true 32697 :=
  at117p59l11batch0Ok.1

private def at117p14l9batch0 : List Branch :=
  [⟨16, true, 32700, [], 0x0c5a⟩,
   ⟨16, true, 32701, [], 0x0c5a⟩,
   ⟨16, true, 32699, [], 0x0c5a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p14l9batch0Ok : proved 117 644 14 9 at117p14l9batch0 := by
  apply History.verify_sound (p := prefix14p9u117) prefix14p9u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at117p14l9m17r32700 : Cell 117 644 14 9 17 true 32700 :=
  at117p14l9batch0Ok.1

theorem at117p14l9m17r32701 : Cell 117 644 14 9 17 true 32701 :=
  at117p14l9batch0Ok.2.1

theorem at117p14l9m17r32699 : Cell 117 644 14 9 17 true 32699 :=
  at117p14l9batch0Ok.2.2.1

theorem at117p14l9m17r32697 : Cell 117 644 14 9 17 true 32697 :=
  (Cell.halves (i := 14) (l := 9) at117p28l10m17r32697 (Cell.halves (i := 29) (l := 10) at117p58l11m17r32697 at117p59l11m17r32697))

private def at117p30l10batch0 : List Branch :=
  [⟨16, true, 32699, [], 0x0b5b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p30l10batch0Ok : proved 117 644 30 10 at117p30l10batch0 := by
  apply History.verify_sound (p := prefix30p10u117) prefix30p10u117Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p30l10m17r32699 : Cell 117 644 30 10 17 true 32699 :=
  at117p30l10batch0Ok.1

private def at117p31l10batch0 : List Branch :=
  [⟨16, true, 32699, [], 0x0c58⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p31l10batch0Ok : proved 117 644 31 10 at117p31l10batch0 := by
  apply History.verify_sound (p := prefix31p10u117) prefix31p10u117Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p31l10m17r32699 : Cell 117 644 31 10 17 true 32699 :=
  at117p31l10batch0Ok.1

private def at117p15l9batch0 : List Branch :=
  [⟨16, true, 32700, [], 0x0d59⟩,
   ⟨16, true, 32697, [], 0x0b5a⟩,
   ⟨16, true, 32701, [], 0x0c5a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p15l9batch0Ok : proved 117 644 15 9 at117p15l9batch0 := by
  apply History.verify_sound (p := prefix15p9u117) prefix15p9u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at117p15l9m17r32700 : Cell 117 644 15 9 17 true 32700 :=
  at117p15l9batch0Ok.1

theorem at117p15l9m17r32697 : Cell 117 644 15 9 17 true 32697 :=
  at117p15l9batch0Ok.2.1

theorem at117p15l9m17r32701 : Cell 117 644 15 9 17 true 32701 :=
  at117p15l9batch0Ok.2.2.1

theorem at117p15l9m17r32699 : Cell 117 644 15 9 17 true 32699 :=
  (Cell.halves (i := 15) (l := 9) at117p30l10m17r32699 at117p31l10m17r32699)

end CollatzLocal.Narrow.TwinClaim
end
