module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBI
public import Level.Count.Angles.PrefixBK

/-! # The unmarked estimate at binary skip 117 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at117p12l10batch0 : List Branch :=
  [⟨16, false, 32696, [], 0x0b5b⟩,
   ⟨16, false, 32700, [], 0x0c5b⟩,
   ⟨16, false, 32698, [], 0x0d59⟩,
   ⟨16, false, 32699, [], 0x0d5a⟩,
   ⟨16, false, 32695, [], 0x0c58⟩,
   ⟨16, true, 32700, [], 0x0e5b⟩,
   ⟨16, true, 32698, [], 0x0e5a⟩,
   ⟨16, true, 32697, [], 0x0c5b⟩,
   ⟨16, true, 32701, [], 0x0e5b⟩,
   ⟨16, true, 32699, [], 0x0e5b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p12l10batch0Ok : proved 117 644 12 10 at117p12l10batch0 := by
  apply History.verify_sound (p := prefix12p10u117) prefix12p10u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at117p12l10a17r32696 : Cell 117 644 12 10 17 false 32696 :=
  at117p12l10batch0Ok.1

theorem at117p12l10a17r32700 : Cell 117 644 12 10 17 false 32700 :=
  at117p12l10batch0Ok.2.1

theorem at117p12l10a17r32698 : Cell 117 644 12 10 17 false 32698 :=
  at117p12l10batch0Ok.2.2.1

theorem at117p12l10a17r32699 : Cell 117 644 12 10 17 false 32699 :=
  at117p12l10batch0Ok.2.2.2.1

theorem at117p12l10a17r32695 : Cell 117 644 12 10 17 false 32695 :=
  at117p12l10batch0Ok.2.2.2.2.1

theorem at117p12l10m17r32700 : Cell 117 644 12 10 17 true 32700 :=
  at117p12l10batch0Ok.2.2.2.2.2.1

theorem at117p12l10m17r32698 : Cell 117 644 12 10 17 true 32698 :=
  at117p12l10batch0Ok.2.2.2.2.2.2.1

theorem at117p12l10m17r32697 : Cell 117 644 12 10 17 true 32697 :=
  at117p12l10batch0Ok.2.2.2.2.2.2.2.1

theorem at117p12l10m17r32701 : Cell 117 644 12 10 17 true 32701 :=
  at117p12l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at117p12l10m17r32699 : Cell 117 644 12 10 17 true 32699 :=
  at117p12l10batch0Ok.2.2.2.2.2.2.2.2.2.1

private def at117p26l11batch0 : List Branch :=
  [⟨16, true, 32697, [], 0x0b5c⟩,
   ⟨16, true, 32699, [], 0x0d5a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p26l11batch0Ok : proved 117 644 26 11 at117p26l11batch0 := by
  apply History.verify_sound (p := (warm 26 11 117)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at117p26l11m17r32697 : Cell 117 644 26 11 17 true 32697 :=
  at117p26l11batch0Ok.1

theorem at117p26l11m17r32699 : Cell 117 644 26 11 17 true 32699 :=
  at117p26l11batch0Ok.2.1

private def at117p27l11batch0 : List Branch :=
  [⟨16, true, 32697, [], 0x0d59⟩,
   ⟨16, true, 32699, [], 0x0c5c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p27l11batch0Ok : proved 117 644 27 11 at117p27l11batch0 := by
  apply History.verify_sound (p := (warm 27 11 117)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at117p27l11m17r32697 : Cell 117 644 27 11 17 true 32697 :=
  at117p27l11batch0Ok.1

theorem at117p27l11m17r32699 : Cell 117 644 27 11 17 true 32699 :=
  at117p27l11batch0Ok.2.1

private def at117p13l10batch0 : List Branch :=
  [⟨16, false, 32696, [], 0x0d58⟩,
   ⟨16, false, 32700, [], 0x0c5b⟩,
   ⟨16, false, 32698, [], 0x0c5b⟩,
   ⟨16, false, 32699, [], 0x0c5b⟩,
   ⟨16, false, 32695, [], 0x0a5b⟩,
   ⟨16, true, 32700, [], 0x0e5b⟩,
   ⟨16, true, 32698, [], 0x0d5b⟩,
   ⟨16, true, 32701, [], 0x0e5a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p13l10batch0Ok : proved 117 644 13 10 at117p13l10batch0 := by
  apply History.verify_sound (p := prefix13p10u117) prefix13p10u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at117p13l10a17r32696 : Cell 117 644 13 10 17 false 32696 :=
  at117p13l10batch0Ok.1

theorem at117p13l10a17r32700 : Cell 117 644 13 10 17 false 32700 :=
  at117p13l10batch0Ok.2.1

theorem at117p13l10a17r32698 : Cell 117 644 13 10 17 false 32698 :=
  at117p13l10batch0Ok.2.2.1

theorem at117p13l10a17r32699 : Cell 117 644 13 10 17 false 32699 :=
  at117p13l10batch0Ok.2.2.2.1

theorem at117p13l10a17r32695 : Cell 117 644 13 10 17 false 32695 :=
  at117p13l10batch0Ok.2.2.2.2.1

theorem at117p13l10m17r32700 : Cell 117 644 13 10 17 true 32700 :=
  at117p13l10batch0Ok.2.2.2.2.2.1

theorem at117p13l10m17r32698 : Cell 117 644 13 10 17 true 32698 :=
  at117p13l10batch0Ok.2.2.2.2.2.2.1

theorem at117p13l10m17r32701 : Cell 117 644 13 10 17 true 32701 :=
  at117p13l10batch0Ok.2.2.2.2.2.2.2.1

theorem at117p13l10m17r32697 : Cell 117 644 13 10 17 true 32697 :=
  (Cell.halves (i := 13) (l := 10) at117p26l11m17r32697 at117p27l11m17r32697)

theorem at117p13l10m17r32699 : Cell 117 644 13 10 17 true 32699 :=
  (Cell.halves (i := 13) (l := 10) at117p26l11m17r32699 at117p27l11m17r32699)

end CollatzLocal.Narrow.TwinClaim
end
