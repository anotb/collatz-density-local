module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBC
public import Level.Count.Angles.PrefixBD
public import Level.Count.Angles.PrefixBG

/-! # The unmarked estimate at binary skip 117 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at117p40l12batch0 : List Branch :=
  [⟨16, true, 32698, [], 0x0c5c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p40l12batch0Ok : proved 117 644 40 12 at117p40l12batch0 := by
  apply History.verify_sound (p := (warm 40 12 117)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p40l12m17r32698 : Cell 117 644 40 12 17 true 32698 :=
  at117p40l12batch0Ok.1

private def at117p41l12batch0 : List Branch :=
  [⟨16, true, 32698, [], 0x0b5e135900000b5d0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p41l12batch0Ok : proved 117 644 41 12 at117p41l12batch0 := by
  apply History.verify_sound (p := (warm 41 12 117)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p41l12m17r32698 : Cell 117 644 41 12 17 true 32698 :=
  at117p41l12batch0Ok.1

private def at117p20l11batch0 : List Branch :=
  [⟨16, true, 32700, [], 0x0d5c⟩,
   ⟨16, true, 32699, [], 0x0c5c⟩,
   ⟨16, true, 32695, [], 0x0b5b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p20l11batch0Ok : proved 117 644 20 11 at117p20l11batch0 := by
  apply History.verify_sound (p := prefix20p11u117) prefix20p11u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at117p20l11m17r32700 : Cell 117 644 20 11 17 true 32700 :=
  at117p20l11batch0Ok.1

theorem at117p20l11m17r32699 : Cell 117 644 20 11 17 true 32699 :=
  at117p20l11batch0Ok.2.1

theorem at117p20l11m17r32695 : Cell 117 644 20 11 17 true 32695 :=
  at117p20l11batch0Ok.2.2.1

theorem at117p20l11m17r32698 : Cell 117 644 20 11 17 true 32698 :=
  (Cell.halves (i := 20) (l := 11) at117p40l12m17r32698 at117p41l12m17r32698)

private def at117p21l11batch0 : List Branch :=
  [⟨16, true, 32700, [], 0x0e5b⟩,
   ⟨16, true, 32698, [], 0x0c5c⟩,
   ⟨16, true, 32699, [], 0x0e5a⟩,
   ⟨16, true, 32695, [], 0x0e58⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p21l11batch0Ok : proved 117 644 21 11 at117p21l11batch0 := by
  apply History.verify_sound (p := prefix21p11u117) prefix21p11u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at117p21l11m17r32700 : Cell 117 644 21 11 17 true 32700 :=
  at117p21l11batch0Ok.1

theorem at117p21l11m17r32698 : Cell 117 644 21 11 17 true 32698 :=
  at117p21l11batch0Ok.2.1

theorem at117p21l11m17r32699 : Cell 117 644 21 11 17 true 32699 :=
  at117p21l11batch0Ok.2.2.1

theorem at117p21l11m17r32695 : Cell 117 644 21 11 17 true 32695 :=
  at117p21l11batch0Ok.2.2.2.1

private def at117p10l10batch0 : List Branch :=
  [⟨16, false, 32700, [], 0x0d5b⟩,
   ⟨16, false, 32698, [], 0x0d5a⟩,
   ⟨16, false, 32702, [], 0x0b5b⟩,
   ⟨16, false, 32697, [], 0x0c5b⟩,
   ⟨16, false, 32701, [], 0x0c5b⟩,
   ⟨16, false, 32699, [], 0x0c5b⟩,
   ⟨16, true, 32694, [], 0x0b5b⟩,
   ⟨16, true, 32702, [], 0x0d5b⟩,
   ⟨16, true, 32697, [], 0x0c5b⟩,
   ⟨16, true, 32701, [], 0x0e5b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p10l10batch0Ok : proved 117 644 10 10 at117p10l10batch0 := by
  apply History.verify_sound (p := prefix10p10u117) prefix10p10u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at117p10l10a17r32700 : Cell 117 644 10 10 17 false 32700 :=
  at117p10l10batch0Ok.1

theorem at117p10l10a17r32698 : Cell 117 644 10 10 17 false 32698 :=
  at117p10l10batch0Ok.2.1

theorem at117p10l10a17r32702 : Cell 117 644 10 10 17 false 32702 :=
  at117p10l10batch0Ok.2.2.1

theorem at117p10l10a17r32697 : Cell 117 644 10 10 17 false 32697 :=
  at117p10l10batch0Ok.2.2.2.1

theorem at117p10l10a17r32701 : Cell 117 644 10 10 17 false 32701 :=
  at117p10l10batch0Ok.2.2.2.2.1

theorem at117p10l10a17r32699 : Cell 117 644 10 10 17 false 32699 :=
  at117p10l10batch0Ok.2.2.2.2.2.1

theorem at117p10l10m17r32694 : Cell 117 644 10 10 17 true 32694 :=
  at117p10l10batch0Ok.2.2.2.2.2.2.1

theorem at117p10l10m17r32702 : Cell 117 644 10 10 17 true 32702 :=
  at117p10l10batch0Ok.2.2.2.2.2.2.2.1

theorem at117p10l10m17r32697 : Cell 117 644 10 10 17 true 32697 :=
  at117p10l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at117p10l10m17r32701 : Cell 117 644 10 10 17 true 32701 :=
  at117p10l10batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at117p10l10m17r32700 : Cell 117 644 10 10 17 true 32700 :=
  (Cell.halves (i := 10) (l := 10) at117p20l11m17r32700 at117p21l11m17r32700)

theorem at117p10l10m17r32698 : Cell 117 644 10 10 17 true 32698 :=
  (Cell.halves (i := 10) (l := 10) at117p20l11m17r32698 at117p21l11m17r32698)

theorem at117p10l10m17r32699 : Cell 117 644 10 10 17 true 32699 :=
  (Cell.halves (i := 10) (l := 10) at117p20l11m17r32699 at117p21l11m17r32699)

theorem at117p10l10m17r32695 : Cell 117 644 10 10 17 true 32695 :=
  (Cell.halves (i := 10) (l := 10) at117p20l11m17r32695 at117p21l11m17r32695)

end CollatzLocal.Narrow.TwinClaim
end
