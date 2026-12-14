module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBM
public import Level.Count.Angles.PrefixCB
public import Level.Count.Angles.PrefixCC
public import Level.Count.Angles.PrefixBO
public import Level.Count.Angles.PrefixAA

/-! # The unmarked estimate at binary skip 117 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at117p28l12batch0 : List Branch :=
  [⟨16, false, 32699, [], 0x0b5d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p28l12batch0Ok : proved 117 644 28 12 at117p28l12batch0 := by
  apply History.verify_sound (p := (warm 28 12 117)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p28l12a17r32699 : Cell 117 644 28 12 17 false 32699 :=
  at117p28l12batch0Ok.1

private def at117p29l12batch0 : List Branch :=
  [⟨16, false, 32699, [], 0x0e59⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p29l12batch0Ok : proved 117 644 29 12 at117p29l12batch0 := by
  apply History.verify_sound (p := (warm 29 12 117)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p29l12a17r32699 : Cell 117 644 29 12 17 false 32699 :=
  at117p29l12batch0Ok.1

private def at117p14l11batch0 : List Branch :=
  [⟨16, false, 32698, [], 0x0c5c⟩,
   ⟨16, true, 32700, [], 0x0e5b⟩,
   ⟨16, true, 32698, [], 0x0d5c⟩,
   ⟨16, true, 32701, [], 0x0e5b⟩,
   ⟨16, true, 32699, [], 0x0e5b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p14l11batch0Ok : proved 117 644 14 11 at117p14l11batch0 := by
  apply History.verify_sound (p := prefix14p11u117) prefix14p11u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at117p14l11a17r32698 : Cell 117 644 14 11 17 false 32698 :=
  at117p14l11batch0Ok.1

theorem at117p14l11m17r32700 : Cell 117 644 14 11 17 true 32700 :=
  at117p14l11batch0Ok.2.1

theorem at117p14l11m17r32698 : Cell 117 644 14 11 17 true 32698 :=
  at117p14l11batch0Ok.2.2.1

theorem at117p14l11m17r32701 : Cell 117 644 14 11 17 true 32701 :=
  at117p14l11batch0Ok.2.2.2.1

theorem at117p14l11m17r32699 : Cell 117 644 14 11 17 true 32699 :=
  at117p14l11batch0Ok.2.2.2.2.1

theorem at117p14l11a17r32699 : Cell 117 644 14 11 17 false 32699 :=
  (Cell.halves (i := 14) (l := 11) at117p28l12a17r32699 at117p29l12a17r32699)

private def at117p30l12batch0 : List Branch :=
  [⟨16, true, 32698, [], 0x0c5c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p30l12batch0Ok : proved 117 644 30 12 at117p30l12batch0 := by
  apply History.verify_sound (p := prefix30p12u117) prefix30p12u117Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p30l12m17r32698 : Cell 117 644 30 12 17 true 32698 :=
  at117p30l12batch0Ok.1

private def at117p31l12batch0 : List Branch :=
  [⟨16, true, 32698, [], 0x0e5a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p31l12batch0Ok : proved 117 644 31 12 at117p31l12batch0 := by
  apply History.verify_sound (p := prefix31p12u117) prefix31p12u117Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p31l12m17r32698 : Cell 117 644 31 12 17 true 32698 :=
  at117p31l12batch0Ok.1

private def at117p15l11batch0 : List Branch :=
  [⟨16, false, 32698, [], 0x0c5a⟩,
   ⟨16, false, 32699, [], 0x0c5c⟩,
   ⟨16, true, 32700, [], 0x0d5c⟩,
   ⟨16, true, 32701, [], 0x0d5b⟩,
   ⟨16, true, 32699, [], 0x0d5c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p15l11batch0Ok : proved 117 644 15 11 at117p15l11batch0 := by
  apply History.verify_sound (p := prefix15p11u117) prefix15p11u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at117p15l11a17r32698 : Cell 117 644 15 11 17 false 32698 :=
  at117p15l11batch0Ok.1

theorem at117p15l11a17r32699 : Cell 117 644 15 11 17 false 32699 :=
  at117p15l11batch0Ok.2.1

theorem at117p15l11m17r32700 : Cell 117 644 15 11 17 true 32700 :=
  at117p15l11batch0Ok.2.2.1

theorem at117p15l11m17r32701 : Cell 117 644 15 11 17 true 32701 :=
  at117p15l11batch0Ok.2.2.2.1

theorem at117p15l11m17r32699 : Cell 117 644 15 11 17 true 32699 :=
  at117p15l11batch0Ok.2.2.2.2.1

theorem at117p15l11m17r32698 : Cell 117 644 15 11 17 true 32698 :=
  (Cell.halves (i := 15) (l := 11) at117p30l12m17r32698 at117p31l12m17r32698)

private def at117p7l10batch0 : List Branch :=
  [⟨16, false, 2616, [], 0x0f53⟩,
   ⟨16, false, 32696, [], 0x0c5b⟩,
   ⟨16, false, 32700, [], 0x0e5b⟩,
   ⟨16, false, 32702, [], 0x0c5b⟩,
   ⟨16, false, 32697, [], 0x0c5b⟩,
   ⟨16, false, 32701, [], 0x0d5b⟩,
   ⟨16, false, 32695, [], 0x0b5b⟩,
   ⟨16, true, 32696, [], 0x0e5a⟩,
   ⟨11, true, 66, [], 0x0d530d530000⟩,
   ⟨16, true, 32694, [], 0x0b5b⟩,
   ⟨16, true, 32702, [], 0x0d5b⟩,
   ⟨16, true, 32697, [], 0x0e5b⟩,
   ⟨13, true, 1079, [], 0x0e53⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p7l10batch0Ok : proved 117 644 7 10 at117p7l10batch0 := by
  apply History.verify_sound (p := prefix7p10u117) prefix7p10u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at117p7l10a17r2616 : Cell 117 644 7 10 17 false 2616 :=
  at117p7l10batch0Ok.1

theorem at117p7l10a17r32696 : Cell 117 644 7 10 17 false 32696 :=
  at117p7l10batch0Ok.2.1

theorem at117p7l10a17r32700 : Cell 117 644 7 10 17 false 32700 :=
  at117p7l10batch0Ok.2.2.1

theorem at117p7l10a17r32702 : Cell 117 644 7 10 17 false 32702 :=
  at117p7l10batch0Ok.2.2.2.1

theorem at117p7l10a17r32697 : Cell 117 644 7 10 17 false 32697 :=
  at117p7l10batch0Ok.2.2.2.2.1

theorem at117p7l10a17r32701 : Cell 117 644 7 10 17 false 32701 :=
  at117p7l10batch0Ok.2.2.2.2.2.1

theorem at117p7l10a17r32695 : Cell 117 644 7 10 17 false 32695 :=
  at117p7l10batch0Ok.2.2.2.2.2.2.1

theorem at117p7l10m17r32696 : Cell 117 644 7 10 17 true 32696 :=
  at117p7l10batch0Ok.2.2.2.2.2.2.2.1

theorem at117p7l10m12r66 : Cell 117 644 7 10 12 true 66 :=
  at117p7l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at117p7l10m17r32694 : Cell 117 644 7 10 17 true 32694 :=
  at117p7l10batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at117p7l10m17r32702 : Cell 117 644 7 10 17 true 32702 :=
  at117p7l10batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at117p7l10m17r32697 : Cell 117 644 7 10 17 true 32697 :=
  at117p7l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at117p7l10m14r1079 : Cell 117 644 7 10 14 true 1079 :=
  at117p7l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at117p7l10a17r32698 : Cell 117 644 7 10 17 false 32698 :=
  (Cell.halves (i := 7) (l := 10) at117p14l11a17r32698 at117p15l11a17r32698)

theorem at117p7l10a17r32699 : Cell 117 644 7 10 17 false 32699 :=
  (Cell.halves (i := 7) (l := 10) at117p14l11a17r32699 at117p15l11a17r32699)

theorem at117p7l10m17r32700 : Cell 117 644 7 10 17 true 32700 :=
  (Cell.halves (i := 7) (l := 10) at117p14l11m17r32700 at117p15l11m17r32700)

theorem at117p7l10m17r32698 : Cell 117 644 7 10 17 true 32698 :=
  (Cell.halves (i := 7) (l := 10) at117p14l11m17r32698 at117p15l11m17r32698)

theorem at117p7l10m17r32701 : Cell 117 644 7 10 17 true 32701 :=
  (Cell.halves (i := 7) (l := 10) at117p14l11m17r32701 at117p15l11m17r32701)

theorem at117p7l10m17r32699 : Cell 117 644 7 10 17 true 32699 :=
  (Cell.halves (i := 7) (l := 10) at117p14l11m17r32699 at117p15l11m17r32699)

end CollatzLocal.Narrow.TwinClaim
end
