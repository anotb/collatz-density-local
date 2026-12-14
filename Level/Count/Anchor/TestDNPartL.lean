module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAS
public import Level.Count.Angles.PrefixAX
public import Level.Count.Angles.PrefixR
public import Level.Count.Angles.PrefixBM
public import Level.Count.Angles.PrefixBO
public import Level.Count.Angles.PrefixW

/-! # The unmarked estimate at binary skip 117 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at117p12l12batch0 : List Branch :=
  [⟨16, true, 32697, [], 0x0c5c⟩,
   ⟨16, true, 32699, [], 0x0d5d⟩,
   ⟨16, true, 32695, [], 0x0a5f155900000b5e00000b5d00000b5d0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p12l12batch0Ok : proved 117 644 12 12 at117p12l12batch0 := by
  apply History.verify_sound (p := prefix12p12u117) prefix12p12u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at117p12l12m17r32697 : Cell 117 644 12 12 17 true 32697 :=
  at117p12l12batch0Ok.1

theorem at117p12l12m17r32699 : Cell 117 644 12 12 17 true 32699 :=
  at117p12l12batch0Ok.2.1

theorem at117p12l12m17r32695 : Cell 117 644 12 12 17 true 32695 :=
  at117p12l12batch0Ok.2.2.1

private def at117p13l12batch0 : List Branch :=
  [⟨16, true, 32697, [], 0x0c5d135a00000c5d0000⟩,
   ⟨16, true, 32699, [], 0x0e5c⟩,
   ⟨16, true, 32695, [], 0x0b5d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p13l12batch0Ok : proved 117 644 13 12 at117p13l12batch0 := by
  apply History.verify_sound (p := prefix13p12u117) prefix13p12u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at117p13l12m17r32697 : Cell 117 644 13 12 17 true 32697 :=
  at117p13l12batch0Ok.1

theorem at117p13l12m17r32699 : Cell 117 644 13 12 17 true 32699 :=
  at117p13l12batch0Ok.2.1

theorem at117p13l12m17r32695 : Cell 117 644 13 12 17 true 32695 :=
  at117p13l12batch0Ok.2.2.1

private def at117p6l11batch0 : List Branch :=
  [⟨16, false, 32696, [], 0x0d5a⟩,
   ⟨16, false, 32700, [], 0x0e5b⟩,
   ⟨16, false, 32698, [], 0x0e5b⟩,
   ⟨16, false, 32697, [], 0x0d5b⟩,
   ⟨16, false, 32701, [], 0x0d5b⟩,
   ⟨16, false, 32699, [], 0x0e5c⟩,
   ⟨16, true, 32696, [], 0x0c5c⟩,
   ⟨16, true, 32700, [], 0x0f5c⟩,
   ⟨16, true, 32698, [], 0x0e5c⟩,
   ⟨16, true, 32694, [], 0x0b5c⟩,
   ⟨16, true, 32702, [], 0x0e59⟩,
   ⟨16, true, 32693, [], 0x0b5c⟩,
   ⟨16, true, 32701, [], 0x0e5c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p6l11batch0Ok : proved 117 644 6 11 at117p6l11batch0 := by
  apply History.verify_sound (p := prefix6p11u117) prefix6p11u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at117p6l11a17r32696 : Cell 117 644 6 11 17 false 32696 :=
  at117p6l11batch0Ok.1

theorem at117p6l11a17r32700 : Cell 117 644 6 11 17 false 32700 :=
  at117p6l11batch0Ok.2.1

theorem at117p6l11a17r32698 : Cell 117 644 6 11 17 false 32698 :=
  at117p6l11batch0Ok.2.2.1

theorem at117p6l11a17r32697 : Cell 117 644 6 11 17 false 32697 :=
  at117p6l11batch0Ok.2.2.2.1

theorem at117p6l11a17r32701 : Cell 117 644 6 11 17 false 32701 :=
  at117p6l11batch0Ok.2.2.2.2.1

theorem at117p6l11a17r32699 : Cell 117 644 6 11 17 false 32699 :=
  at117p6l11batch0Ok.2.2.2.2.2.1

theorem at117p6l11m17r32696 : Cell 117 644 6 11 17 true 32696 :=
  at117p6l11batch0Ok.2.2.2.2.2.2.1

theorem at117p6l11m17r32700 : Cell 117 644 6 11 17 true 32700 :=
  at117p6l11batch0Ok.2.2.2.2.2.2.2.1

theorem at117p6l11m17r32698 : Cell 117 644 6 11 17 true 32698 :=
  at117p6l11batch0Ok.2.2.2.2.2.2.2.2.1

theorem at117p6l11m17r32694 : Cell 117 644 6 11 17 true 32694 :=
  at117p6l11batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at117p6l11m17r32702 : Cell 117 644 6 11 17 true 32702 :=
  at117p6l11batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at117p6l11m17r32693 : Cell 117 644 6 11 17 true 32693 :=
  at117p6l11batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at117p6l11m17r32701 : Cell 117 644 6 11 17 true 32701 :=
  at117p6l11batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at117p6l11m17r32697 : Cell 117 644 6 11 17 true 32697 :=
  (Cell.halves (i := 6) (l := 11) at117p12l12m17r32697 at117p13l12m17r32697)

theorem at117p6l11m17r32699 : Cell 117 644 6 11 17 true 32699 :=
  (Cell.halves (i := 6) (l := 11) at117p12l12m17r32699 at117p13l12m17r32699)

theorem at117p6l11m17r32695 : Cell 117 644 6 11 17 true 32695 :=
  (Cell.halves (i := 6) (l := 11) at117p12l12m17r32695 at117p13l12m17r32695)

private def at117p14l12batch0 : List Branch :=
  [⟨16, false, 32700, [], 0x0c5c⟩,
   ⟨16, true, 32700, [], 0x0d5c⟩,
   ⟨16, true, 32698, [], 0x0e5b⟩,
   ⟨16, true, 32693, [], 0x0a5d⟩,
   ⟨16, true, 32701, [], 0x0c5d1354000012540000⟩,
   ⟨16, true, 32699, [], 0x0e5c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p14l12batch0Ok : proved 117 644 14 12 at117p14l12batch0 := by
  apply History.verify_sound (p := prefix14p12u117) prefix14p12u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at117p14l12a17r32700 : Cell 117 644 14 12 17 false 32700 :=
  at117p14l12batch0Ok.1

theorem at117p14l12m17r32700 : Cell 117 644 14 12 17 true 32700 :=
  at117p14l12batch0Ok.2.1

theorem at117p14l12m17r32698 : Cell 117 644 14 12 17 true 32698 :=
  at117p14l12batch0Ok.2.2.1

theorem at117p14l12m17r32693 : Cell 117 644 14 12 17 true 32693 :=
  at117p14l12batch0Ok.2.2.2.1

theorem at117p14l12m17r32701 : Cell 117 644 14 12 17 true 32701 :=
  at117p14l12batch0Ok.2.2.2.2.1

theorem at117p14l12m17r32699 : Cell 117 644 14 12 17 true 32699 :=
  at117p14l12batch0Ok.2.2.2.2.2.1

private def at117p15l12batch0 : List Branch :=
  [⟨16, false, 32700, [], 0x0e5a⟩,
   ⟨16, true, 32700, [], 0x0c5d12540000⟩,
   ⟨16, true, 32698, [], 0x0d5c⟩,
   ⟨16, true, 32693, [], 0x0a5e145700000a5d00000a5d0000⟩,
   ⟨16, true, 32701, [], 0x0c5c⟩,
   ⟨16, true, 32699, [], 0x0e5b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p15l12batch0Ok : proved 117 644 15 12 at117p15l12batch0 := by
  apply History.verify_sound (p := prefix15p12u117) prefix15p12u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at117p15l12a17r32700 : Cell 117 644 15 12 17 false 32700 :=
  at117p15l12batch0Ok.1

theorem at117p15l12m17r32700 : Cell 117 644 15 12 17 true 32700 :=
  at117p15l12batch0Ok.2.1

theorem at117p15l12m17r32698 : Cell 117 644 15 12 17 true 32698 :=
  at117p15l12batch0Ok.2.2.1

theorem at117p15l12m17r32693 : Cell 117 644 15 12 17 true 32693 :=
  at117p15l12batch0Ok.2.2.2.1

theorem at117p15l12m17r32701 : Cell 117 644 15 12 17 true 32701 :=
  at117p15l12batch0Ok.2.2.2.2.1

theorem at117p15l12m17r32699 : Cell 117 644 15 12 17 true 32699 :=
  at117p15l12batch0Ok.2.2.2.2.2.1

private def at117p7l11batch0 : List Branch :=
  [⟨16, false, 32696, [], 0x0c5b⟩,
   ⟨16, false, 32698, [], 0x0d5c⟩,
   ⟨16, false, 32697, [], 0x0c5c⟩,
   ⟨16, false, 32701, [], 0x0e59⟩,
   ⟨16, false, 32699, [], 0x0e5b⟩,
   ⟨16, true, 32696, [], 0x0d5b⟩,
   ⟨16, true, 32694, [], 0x0e59⟩,
   ⟨16, true, 32702, [], 0x0c5c⟩,
   ⟨16, true, 32697, [], 0x0d5c⟩,
   ⟨16, true, 32695, [], 0x0c5c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p7l11batch0Ok : proved 117 644 7 11 at117p7l11batch0 := by
  apply History.verify_sound (p := prefix7p11u117) prefix7p11u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at117p7l11a17r32696 : Cell 117 644 7 11 17 false 32696 :=
  at117p7l11batch0Ok.1

theorem at117p7l11a17r32698 : Cell 117 644 7 11 17 false 32698 :=
  at117p7l11batch0Ok.2.1

theorem at117p7l11a17r32697 : Cell 117 644 7 11 17 false 32697 :=
  at117p7l11batch0Ok.2.2.1

theorem at117p7l11a17r32701 : Cell 117 644 7 11 17 false 32701 :=
  at117p7l11batch0Ok.2.2.2.1

theorem at117p7l11a17r32699 : Cell 117 644 7 11 17 false 32699 :=
  at117p7l11batch0Ok.2.2.2.2.1

theorem at117p7l11m17r32696 : Cell 117 644 7 11 17 true 32696 :=
  at117p7l11batch0Ok.2.2.2.2.2.1

theorem at117p7l11m17r32694 : Cell 117 644 7 11 17 true 32694 :=
  at117p7l11batch0Ok.2.2.2.2.2.2.1

theorem at117p7l11m17r32702 : Cell 117 644 7 11 17 true 32702 :=
  at117p7l11batch0Ok.2.2.2.2.2.2.2.1

theorem at117p7l11m17r32697 : Cell 117 644 7 11 17 true 32697 :=
  at117p7l11batch0Ok.2.2.2.2.2.2.2.2.1

theorem at117p7l11m17r32695 : Cell 117 644 7 11 17 true 32695 :=
  at117p7l11batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at117p7l11a17r32700 : Cell 117 644 7 11 17 false 32700 :=
  (Cell.halves (i := 7) (l := 11) at117p14l12a17r32700 at117p15l12a17r32700)

theorem at117p7l11m17r32700 : Cell 117 644 7 11 17 true 32700 :=
  (Cell.halves (i := 7) (l := 11) at117p14l12m17r32700 at117p15l12m17r32700)

theorem at117p7l11m17r32698 : Cell 117 644 7 11 17 true 32698 :=
  (Cell.halves (i := 7) (l := 11) at117p14l12m17r32698 at117p15l12m17r32698)

theorem at117p7l11m17r32693 : Cell 117 644 7 11 17 true 32693 :=
  (Cell.halves (i := 7) (l := 11) at117p14l12m17r32693 at117p15l12m17r32693)

theorem at117p7l11m17r32701 : Cell 117 644 7 11 17 true 32701 :=
  (Cell.halves (i := 7) (l := 11) at117p14l12m17r32701 at117p15l12m17r32701)

theorem at117p7l11m17r32699 : Cell 117 644 7 11 17 true 32699 :=
  (Cell.halves (i := 7) (l := 11) at117p14l12m17r32699 at117p15l12m17r32699)

end CollatzLocal.Narrow.TwinClaim
end
