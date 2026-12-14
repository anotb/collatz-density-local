module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBF
public import Level.Count.Angles.PrefixM
public import Level.Count.Angles.PrefixBH
public import Level.Count.Angles.PrefixN

/-! # The unmarked estimate at binary skip 117 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at117p8l12batch0 : List Branch :=
  [⟨16, false, 32700, [], 0x0e5b⟩,
   ⟨16, false, 32698, [], 0x0d5c⟩,
   ⟨16, false, 32699, [], 0x0c5d125a0000⟩,
   ⟨16, true, 32696, [], 0x0c5d12590000⟩,
   ⟨16, true, 32700, [], 0x0f5b⟩,
   ⟨16, true, 32698, [], 0x0e5c⟩,
   ⟨16, true, 32699, [], 0x0c5f155b00000c5e00000c5e00000d5d0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p8l12batch0Ok : proved 117 644 8 12 at117p8l12batch0 := by
  apply History.verify_sound (p := prefix8p12u117) prefix8p12u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at117p8l12a17r32700 : Cell 117 644 8 12 17 false 32700 :=
  at117p8l12batch0Ok.1

theorem at117p8l12a17r32698 : Cell 117 644 8 12 17 false 32698 :=
  at117p8l12batch0Ok.2.1

theorem at117p8l12a17r32699 : Cell 117 644 8 12 17 false 32699 :=
  at117p8l12batch0Ok.2.2.1

theorem at117p8l12m17r32696 : Cell 117 644 8 12 17 true 32696 :=
  at117p8l12batch0Ok.2.2.2.1

theorem at117p8l12m17r32700 : Cell 117 644 8 12 17 true 32700 :=
  at117p8l12batch0Ok.2.2.2.2.1

theorem at117p8l12m17r32698 : Cell 117 644 8 12 17 true 32698 :=
  at117p8l12batch0Ok.2.2.2.2.2.1

theorem at117p8l12m17r32699 : Cell 117 644 8 12 17 true 32699 :=
  at117p8l12batch0Ok.2.2.2.2.2.2.1

private def at117p9l12batch0 : List Branch :=
  [⟨16, false, 32700, [], 0x0c5c⟩,
   ⟨16, false, 32698, [], 0x0c5d125a0000⟩,
   ⟨16, false, 32699, [], 0x0d5c⟩,
   ⟨16, true, 32696, [], 0x0c5c⟩,
   ⟨16, true, 32700, [], 0x0e5c⟩,
   ⟨16, true, 32698, [], 0x0d5c⟩,
   ⟨16, true, 32699, [], 0x0e5c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p9l12batch0Ok : proved 117 644 9 12 at117p9l12batch0 := by
  apply History.verify_sound (p := prefix9p12u117) prefix9p12u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at117p9l12a17r32700 : Cell 117 644 9 12 17 false 32700 :=
  at117p9l12batch0Ok.1

theorem at117p9l12a17r32698 : Cell 117 644 9 12 17 false 32698 :=
  at117p9l12batch0Ok.2.1

theorem at117p9l12a17r32699 : Cell 117 644 9 12 17 false 32699 :=
  at117p9l12batch0Ok.2.2.1

theorem at117p9l12m17r32696 : Cell 117 644 9 12 17 true 32696 :=
  at117p9l12batch0Ok.2.2.2.1

theorem at117p9l12m17r32700 : Cell 117 644 9 12 17 true 32700 :=
  at117p9l12batch0Ok.2.2.2.2.1

theorem at117p9l12m17r32698 : Cell 117 644 9 12 17 true 32698 :=
  at117p9l12batch0Ok.2.2.2.2.2.1

theorem at117p9l12m17r32699 : Cell 117 644 9 12 17 true 32699 :=
  at117p9l12batch0Ok.2.2.2.2.2.2.1

private def at117p4l11batch0 : List Branch :=
  [⟨16, false, 32696, [], 0x0d5b⟩,
   ⟨16, false, 32697, [], 0x0d5c⟩,
   ⟨16, false, 32701, [], 0x0e5b⟩,
   ⟨16, false, 2615, [], 0x0f54⟩,
   ⟨16, true, 32702, [], 0x0c5c⟩,
   ⟨12, true, 65, [], 0x0d54⟩,
   ⟨16, true, 32697, [], 0x0e5c⟩,
   ⟨16, true, 32701, [], 0x0f5b⟩,
   ⟨16, true, 32695, [], 0x0d5b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p4l11batch0Ok : proved 117 644 4 11 at117p4l11batch0 := by
  apply History.verify_sound (p := prefix4p11u117) prefix4p11u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at117p4l11a17r32696 : Cell 117 644 4 11 17 false 32696 :=
  at117p4l11batch0Ok.1

theorem at117p4l11a17r32697 : Cell 117 644 4 11 17 false 32697 :=
  at117p4l11batch0Ok.2.1

theorem at117p4l11a17r32701 : Cell 117 644 4 11 17 false 32701 :=
  at117p4l11batch0Ok.2.2.1

theorem at117p4l11a17r2615 : Cell 117 644 4 11 17 false 2615 :=
  at117p4l11batch0Ok.2.2.2.1

theorem at117p4l11m17r32702 : Cell 117 644 4 11 17 true 32702 :=
  at117p4l11batch0Ok.2.2.2.2.1

theorem at117p4l11m13r65 : Cell 117 644 4 11 13 true 65 :=
  at117p4l11batch0Ok.2.2.2.2.2.1

theorem at117p4l11m17r32697 : Cell 117 644 4 11 17 true 32697 :=
  at117p4l11batch0Ok.2.2.2.2.2.2.1

theorem at117p4l11m17r32701 : Cell 117 644 4 11 17 true 32701 :=
  at117p4l11batch0Ok.2.2.2.2.2.2.2.1

theorem at117p4l11m17r32695 : Cell 117 644 4 11 17 true 32695 :=
  at117p4l11batch0Ok.2.2.2.2.2.2.2.2.1

theorem at117p4l11a17r32700 : Cell 117 644 4 11 17 false 32700 :=
  (Cell.halves (i := 4) (l := 11) at117p8l12a17r32700 at117p9l12a17r32700)

theorem at117p4l11a17r32698 : Cell 117 644 4 11 17 false 32698 :=
  (Cell.halves (i := 4) (l := 11) at117p8l12a17r32698 at117p9l12a17r32698)

theorem at117p4l11a17r32699 : Cell 117 644 4 11 17 false 32699 :=
  (Cell.halves (i := 4) (l := 11) at117p8l12a17r32699 at117p9l12a17r32699)

theorem at117p4l11m17r32696 : Cell 117 644 4 11 17 true 32696 :=
  (Cell.halves (i := 4) (l := 11) at117p8l12m17r32696 at117p9l12m17r32696)

theorem at117p4l11m17r32700 : Cell 117 644 4 11 17 true 32700 :=
  (Cell.halves (i := 4) (l := 11) at117p8l12m17r32700 at117p9l12m17r32700)

theorem at117p4l11m17r32698 : Cell 117 644 4 11 17 true 32698 :=
  (Cell.halves (i := 4) (l := 11) at117p8l12m17r32698 at117p9l12m17r32698)

theorem at117p4l11m17r32699 : Cell 117 644 4 11 17 true 32699 :=
  (Cell.halves (i := 4) (l := 11) at117p8l12m17r32699 at117p9l12m17r32699)

private def at117p10l12batch0 : List Branch :=
  [⟨16, false, 32699, [], 0x0d5c⟩,
   ⟨16, true, 32700, [], 0x0e5c⟩,
   ⟨16, true, 32698, [], 0x0d5d12590000⟩,
   ⟨16, true, 32697, [], 0x0d5b⟩,
   ⟨16, true, 32699, [], 0x0e5c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p10l12batch0Ok : proved 117 644 10 12 at117p10l12batch0 := by
  apply History.verify_sound (p := prefix10p12u117) prefix10p12u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at117p10l12a17r32699 : Cell 117 644 10 12 17 false 32699 :=
  at117p10l12batch0Ok.1

theorem at117p10l12m17r32700 : Cell 117 644 10 12 17 true 32700 :=
  at117p10l12batch0Ok.2.1

theorem at117p10l12m17r32698 : Cell 117 644 10 12 17 true 32698 :=
  at117p10l12batch0Ok.2.2.1

theorem at117p10l12m17r32697 : Cell 117 644 10 12 17 true 32697 :=
  at117p10l12batch0Ok.2.2.2.1

theorem at117p10l12m17r32699 : Cell 117 644 10 12 17 true 32699 :=
  at117p10l12batch0Ok.2.2.2.2.1

private def at117p11l12batch0 : List Branch :=
  [⟨16, false, 32699, [], 0x0d5b⟩,
   ⟨16, true, 32700, [], 0x0e5b⟩,
   ⟨16, true, 32698, [], 0x0d5c⟩,
   ⟨16, true, 32697, [], 0x0c5c⟩,
   ⟨16, true, 32699, [], 0x0d5d125a0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p11l12batch0Ok : proved 117 644 11 12 at117p11l12batch0 := by
  apply History.verify_sound (p := prefix11p12u117) prefix11p12u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at117p11l12a17r32699 : Cell 117 644 11 12 17 false 32699 :=
  at117p11l12batch0Ok.1

theorem at117p11l12m17r32700 : Cell 117 644 11 12 17 true 32700 :=
  at117p11l12batch0Ok.2.1

theorem at117p11l12m17r32698 : Cell 117 644 11 12 17 true 32698 :=
  at117p11l12batch0Ok.2.2.1

theorem at117p11l12m17r32697 : Cell 117 644 11 12 17 true 32697 :=
  at117p11l12batch0Ok.2.2.2.1

theorem at117p11l12m17r32699 : Cell 117 644 11 12 17 true 32699 :=
  at117p11l12batch0Ok.2.2.2.2.1

private def at117p5l11batch0 : List Branch :=
  [⟨16, false, 32696, [], 0x0c5c⟩,
   ⟨16, false, 32700, [], 0x0e5c⟩,
   ⟨16, false, 32698, [], 0x0d5c⟩,
   ⟨16, false, 32697, [], 0x0d5b⟩,
   ⟨16, false, 32701, [], 0x0d5c⟩,
   ⟨16, false, 2615, [], 0x0e54⟩,
   ⟨16, true, 32696, [], 0x0e5b⟩,
   ⟨16, true, 32702, [], 0x0d5b⟩,
   ⟨12, true, 65, [], 0x0d54⟩,
   ⟨16, true, 32701, [], 0x0e5b⟩,
   ⟨16, true, 32695, [], 0x0c5c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p5l11batch0Ok : proved 117 644 5 11 at117p5l11batch0 := by
  apply History.verify_sound (p := prefix5p11u117) prefix5p11u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at117p5l11a17r32696 : Cell 117 644 5 11 17 false 32696 :=
  at117p5l11batch0Ok.1

theorem at117p5l11a17r32700 : Cell 117 644 5 11 17 false 32700 :=
  at117p5l11batch0Ok.2.1

theorem at117p5l11a17r32698 : Cell 117 644 5 11 17 false 32698 :=
  at117p5l11batch0Ok.2.2.1

theorem at117p5l11a17r32697 : Cell 117 644 5 11 17 false 32697 :=
  at117p5l11batch0Ok.2.2.2.1

theorem at117p5l11a17r32701 : Cell 117 644 5 11 17 false 32701 :=
  at117p5l11batch0Ok.2.2.2.2.1

theorem at117p5l11a17r2615 : Cell 117 644 5 11 17 false 2615 :=
  at117p5l11batch0Ok.2.2.2.2.2.1

theorem at117p5l11m17r32696 : Cell 117 644 5 11 17 true 32696 :=
  at117p5l11batch0Ok.2.2.2.2.2.2.1

theorem at117p5l11m17r32702 : Cell 117 644 5 11 17 true 32702 :=
  at117p5l11batch0Ok.2.2.2.2.2.2.2.1

theorem at117p5l11m13r65 : Cell 117 644 5 11 13 true 65 :=
  at117p5l11batch0Ok.2.2.2.2.2.2.2.2.1

theorem at117p5l11m17r32701 : Cell 117 644 5 11 17 true 32701 :=
  at117p5l11batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at117p5l11m17r32695 : Cell 117 644 5 11 17 true 32695 :=
  at117p5l11batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at117p5l11a17r32699 : Cell 117 644 5 11 17 false 32699 :=
  (Cell.halves (i := 5) (l := 11) at117p10l12a17r32699 at117p11l12a17r32699)

theorem at117p5l11m17r32700 : Cell 117 644 5 11 17 true 32700 :=
  (Cell.halves (i := 5) (l := 11) at117p10l12m17r32700 at117p11l12m17r32700)

theorem at117p5l11m17r32698 : Cell 117 644 5 11 17 true 32698 :=
  (Cell.halves (i := 5) (l := 11) at117p10l12m17r32698 at117p11l12m17r32698)

theorem at117p5l11m17r32697 : Cell 117 644 5 11 17 true 32697 :=
  (Cell.halves (i := 5) (l := 11) at117p10l12m17r32697 at117p11l12m17r32697)

theorem at117p5l11m17r32699 : Cell 117 644 5 11 17 true 32699 :=
  (Cell.halves (i := 5) (l := 11) at117p10l12m17r32699 at117p11l12m17r32699)

end CollatzLocal.Narrow.TwinClaim
end
