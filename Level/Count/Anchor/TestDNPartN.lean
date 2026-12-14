module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBP
public import Level.Count.Angles.PrefixAB
public import Level.Count.Angles.PrefixBS
public import Level.Count.Angles.PrefixBU
public import Level.Count.Angles.PrefixAK

/-! # The unmarked estimate at binary skip 117 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at117p16l12batch0 : List Branch :=
  [⟨16, true, 32698, [], 0x0d5c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p16l12batch0Ok : proved 117 644 16 12 at117p16l12batch0 := by
  apply History.verify_sound (p := prefix16p12u117) prefix16p12u117Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p16l12m17r32698 : Cell 117 644 16 12 17 true 32698 :=
  at117p16l12batch0Ok.1

private def at117p17l12batch0 : List Branch :=
  [⟨16, true, 32698, [], 0x0e5b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p17l12batch0Ok : proved 117 644 17 12 at117p17l12batch0 := by
  apply History.verify_sound (p := prefix17p12u117) prefix17p12u117Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p17l12m17r32698 : Cell 117 644 17 12 17 true 32698 :=
  at117p17l12batch0Ok.1

private def at117p8l11batch0 : List Branch :=
  [⟨16, false, 32700, [], 0x0d5c⟩,
   ⟨16, false, 32698, [], 0x0d5b⟩,
   ⟨16, false, 32697, [], 0x0e5a⟩,
   ⟨16, false, 32699, [], 0x0d5c⟩,
   ⟨16, false, 32695, [], 0x0e59⟩,
   ⟨16, true, 32696, [], 0x0c5c⟩,
   ⟨16, true, 32700, [], 0x0e5c⟩,
   ⟨16, true, 32697, [], 0x0e5b⟩,
   ⟨16, true, 32701, [], 0x0d5c⟩,
   ⟨16, true, 32699, [], 0x0f5c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p8l11batch0Ok : proved 117 644 8 11 at117p8l11batch0 := by
  apply History.verify_sound (p := prefix8p11u117) prefix8p11u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at117p8l11a17r32700 : Cell 117 644 8 11 17 false 32700 :=
  at117p8l11batch0Ok.1

theorem at117p8l11a17r32698 : Cell 117 644 8 11 17 false 32698 :=
  at117p8l11batch0Ok.2.1

theorem at117p8l11a17r32697 : Cell 117 644 8 11 17 false 32697 :=
  at117p8l11batch0Ok.2.2.1

theorem at117p8l11a17r32699 : Cell 117 644 8 11 17 false 32699 :=
  at117p8l11batch0Ok.2.2.2.1

theorem at117p8l11a17r32695 : Cell 117 644 8 11 17 false 32695 :=
  at117p8l11batch0Ok.2.2.2.2.1

theorem at117p8l11m17r32696 : Cell 117 644 8 11 17 true 32696 :=
  at117p8l11batch0Ok.2.2.2.2.2.1

theorem at117p8l11m17r32700 : Cell 117 644 8 11 17 true 32700 :=
  at117p8l11batch0Ok.2.2.2.2.2.2.1

theorem at117p8l11m17r32697 : Cell 117 644 8 11 17 true 32697 :=
  at117p8l11batch0Ok.2.2.2.2.2.2.2.1

theorem at117p8l11m17r32701 : Cell 117 644 8 11 17 true 32701 :=
  at117p8l11batch0Ok.2.2.2.2.2.2.2.2.1

theorem at117p8l11m17r32699 : Cell 117 644 8 11 17 true 32699 :=
  at117p8l11batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at117p8l11m17r32698 : Cell 117 644 8 11 17 true 32698 :=
  (Cell.halves (i := 8) (l := 11) at117p16l12m17r32698 at117p17l12m17r32698)

private def at117p18l12batch0 : List Branch :=
  [⟨16, false, 32698, [], 0x0c5c⟩,
   ⟨16, false, 32699, [], 0x0e5a⟩,
   ⟨16, true, 32700, [], 0x0e5b⟩,
   ⟨16, true, 32699, [], 0x0e5b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p18l12batch0Ok : proved 117 644 18 12 at117p18l12batch0 := by
  apply History.verify_sound (p := prefix18p12u117) prefix18p12u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at117p18l12a17r32698 : Cell 117 644 18 12 17 false 32698 :=
  at117p18l12batch0Ok.1

theorem at117p18l12a17r32699 : Cell 117 644 18 12 17 false 32699 :=
  at117p18l12batch0Ok.2.1

theorem at117p18l12m17r32700 : Cell 117 644 18 12 17 true 32700 :=
  at117p18l12batch0Ok.2.2.1

theorem at117p18l12m17r32699 : Cell 117 644 18 12 17 true 32699 :=
  at117p18l12batch0Ok.2.2.2.1

private def at117p19l12batch0 : List Branch :=
  [⟨16, false, 32698, [], 0x0b5e145800000c5d00000c5d0000⟩,
   ⟨16, false, 32699, [], 0x0c5c⟩,
   ⟨16, true, 32700, [], 0x0d5c⟩,
   ⟨16, true, 32699, [], 0x0d5c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p19l12batch0Ok : proved 117 644 19 12 at117p19l12batch0 := by
  apply History.verify_sound (p := prefix19p12u117) prefix19p12u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at117p19l12a17r32698 : Cell 117 644 19 12 17 false 32698 :=
  at117p19l12batch0Ok.1

theorem at117p19l12a17r32699 : Cell 117 644 19 12 17 false 32699 :=
  at117p19l12batch0Ok.2.1

theorem at117p19l12m17r32700 : Cell 117 644 19 12 17 true 32700 :=
  at117p19l12batch0Ok.2.2.1

theorem at117p19l12m17r32699 : Cell 117 644 19 12 17 true 32699 :=
  at117p19l12batch0Ok.2.2.2.1

private def at117p9l11batch0 : List Branch :=
  [⟨16, false, 32700, [], 0x0d5b⟩,
   ⟨16, false, 32697, [], 0x0c5c⟩,
   ⟨16, false, 32695, [], 0x0b5c⟩,
   ⟨16, true, 32696, [], 0x0e5a⟩,
   ⟨16, true, 32698, [], 0x0e5c⟩,
   ⟨16, true, 32697, [], 0x0c5c⟩,
   ⟨16, true, 32701, [], 0x0e5b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p9l11batch0Ok : proved 117 644 9 11 at117p9l11batch0 := by
  apply History.verify_sound (p := prefix9p11u117) prefix9p11u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at117p9l11a17r32700 : Cell 117 644 9 11 17 false 32700 :=
  at117p9l11batch0Ok.1

theorem at117p9l11a17r32697 : Cell 117 644 9 11 17 false 32697 :=
  at117p9l11batch0Ok.2.1

theorem at117p9l11a17r32695 : Cell 117 644 9 11 17 false 32695 :=
  at117p9l11batch0Ok.2.2.1

theorem at117p9l11m17r32696 : Cell 117 644 9 11 17 true 32696 :=
  at117p9l11batch0Ok.2.2.2.1

theorem at117p9l11m17r32698 : Cell 117 644 9 11 17 true 32698 :=
  at117p9l11batch0Ok.2.2.2.2.1

theorem at117p9l11m17r32697 : Cell 117 644 9 11 17 true 32697 :=
  at117p9l11batch0Ok.2.2.2.2.2.1

theorem at117p9l11m17r32701 : Cell 117 644 9 11 17 true 32701 :=
  at117p9l11batch0Ok.2.2.2.2.2.2.1

theorem at117p9l11a17r32698 : Cell 117 644 9 11 17 false 32698 :=
  (Cell.halves (i := 9) (l := 11) at117p18l12a17r32698 at117p19l12a17r32698)

theorem at117p9l11a17r32699 : Cell 117 644 9 11 17 false 32699 :=
  (Cell.halves (i := 9) (l := 11) at117p18l12a17r32699 at117p19l12a17r32699)

theorem at117p9l11m17r32700 : Cell 117 644 9 11 17 true 32700 :=
  (Cell.halves (i := 9) (l := 11) at117p18l12m17r32700 at117p19l12m17r32700)

theorem at117p9l11m17r32699 : Cell 117 644 9 11 17 true 32699 :=
  (Cell.halves (i := 9) (l := 11) at117p18l12m17r32699 at117p19l12m17r32699)

end CollatzLocal.Narrow.TwinClaim
end
