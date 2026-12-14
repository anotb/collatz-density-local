module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBF
public import Level.Count.Angles.PrefixM
public import Level.Count.Angles.PrefixBH
public import Level.Count.Angles.PrefixN

/-! # The unmarked estimate at binary skip 109 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at109p8l12batch0 : List Branch :=
  [⟨16, false, 32704, [], 0x0d55⟩,
   ⟨16, false, 32703, [], 0x0c57⟩,
   ⟨16, true, 32704, [], 0x0e56⟩,
   ⟨16, true, 32702, [], 0x0c57⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p8l12batch0Ok : proved 109 644 8 12 at109p8l12batch0 := by
  apply History.verify_sound (p := prefix8p12u109) prefix8p12u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at109p8l12a17r32704 : Cell 109 644 8 12 17 false 32704 :=
  at109p8l12batch0Ok.1

theorem at109p8l12a17r32703 : Cell 109 644 8 12 17 false 32703 :=
  at109p8l12batch0Ok.2.1

theorem at109p8l12m17r32704 : Cell 109 644 8 12 17 true 32704 :=
  at109p8l12batch0Ok.2.2.1

theorem at109p8l12m17r32702 : Cell 109 644 8 12 17 true 32702 :=
  at109p8l12batch0Ok.2.2.2.1

private def at109p9l12batch0 : List Branch :=
  [⟨16, false, 32704, [], 0x0c57⟩,
   ⟨16, false, 32703, [], 0x0e55⟩,
   ⟨16, true, 32704, [], 0x0c57⟩,
   ⟨16, true, 32702, [], 0x0d56⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p9l12batch0Ok : proved 109 644 9 12 at109p9l12batch0 := by
  apply History.verify_sound (p := prefix9p12u109) prefix9p12u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at109p9l12a17r32704 : Cell 109 644 9 12 17 false 32704 :=
  at109p9l12batch0Ok.1

theorem at109p9l12a17r32703 : Cell 109 644 9 12 17 false 32703 :=
  at109p9l12batch0Ok.2.1

theorem at109p9l12m17r32704 : Cell 109 644 9 12 17 true 32704 :=
  at109p9l12batch0Ok.2.2.1

theorem at109p9l12m17r32702 : Cell 109 644 9 12 17 true 32702 :=
  at109p9l12batch0Ok.2.2.2.1

private def at109p4l11batch0 : List Branch :=
  [⟨16, false, 32700, [], 0x0b57⟩,
   ⟨16, false, 32702, [], 0x0e56⟩,
   ⟨16, false, 32705, [], 0x0d56⟩,
   ⟨16, false, 32701, [], 0x0d56⟩,
   ⟨16, true, 32700, [], 0x0d56⟩,
   ⟨16, true, 32706, [], 0x0c57⟩,
   ⟨16, true, 32705, [], 0x0d57⟩,
   ⟨16, true, 32701, [], 0x0c57⟩,
   ⟨16, true, 32699, [], 0x0b57⟩,
   ⟨16, true, 32703, [], 0x0f57⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p4l11batch0Ok : proved 109 644 4 11 at109p4l11batch0 := by
  apply History.verify_sound (p := prefix4p11u109) prefix4p11u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at109p4l11a17r32700 : Cell 109 644 4 11 17 false 32700 :=
  at109p4l11batch0Ok.1

theorem at109p4l11a17r32702 : Cell 109 644 4 11 17 false 32702 :=
  at109p4l11batch0Ok.2.1

theorem at109p4l11a17r32705 : Cell 109 644 4 11 17 false 32705 :=
  at109p4l11batch0Ok.2.2.1

theorem at109p4l11a17r32701 : Cell 109 644 4 11 17 false 32701 :=
  at109p4l11batch0Ok.2.2.2.1

theorem at109p4l11m17r32700 : Cell 109 644 4 11 17 true 32700 :=
  at109p4l11batch0Ok.2.2.2.2.1

theorem at109p4l11m17r32706 : Cell 109 644 4 11 17 true 32706 :=
  at109p4l11batch0Ok.2.2.2.2.2.1

theorem at109p4l11m17r32705 : Cell 109 644 4 11 17 true 32705 :=
  at109p4l11batch0Ok.2.2.2.2.2.2.1

theorem at109p4l11m17r32701 : Cell 109 644 4 11 17 true 32701 :=
  at109p4l11batch0Ok.2.2.2.2.2.2.2.1

theorem at109p4l11m17r32699 : Cell 109 644 4 11 17 true 32699 :=
  at109p4l11batch0Ok.2.2.2.2.2.2.2.2.1

theorem at109p4l11m17r32703 : Cell 109 644 4 11 17 true 32703 :=
  at109p4l11batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at109p4l11a17r32704 : Cell 109 644 4 11 17 false 32704 :=
  (Cell.halves (i := 4) (l := 11) at109p8l12a17r32704 at109p9l12a17r32704)

theorem at109p4l11a17r32703 : Cell 109 644 4 11 17 false 32703 :=
  (Cell.halves (i := 4) (l := 11) at109p8l12a17r32703 at109p9l12a17r32703)

theorem at109p4l11m17r32704 : Cell 109 644 4 11 17 true 32704 :=
  (Cell.halves (i := 4) (l := 11) at109p8l12m17r32704 at109p9l12m17r32704)

theorem at109p4l11m17r32702 : Cell 109 644 4 11 17 true 32702 :=
  (Cell.halves (i := 4) (l := 11) at109p8l12m17r32702 at109p9l12m17r32702)

private def at109p10l12batch0 : List Branch :=
  [⟨16, false, 32701, [], 0x0b57⟩,
   ⟨16, true, 32704, [], 0x0c57⟩,
   ⟨16, true, 32703, [], 0x0c58124f0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p10l12batch0Ok : proved 109 644 10 12 at109p10l12batch0 := by
  apply History.verify_sound (p := prefix10p12u109) prefix10p12u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at109p10l12a17r32701 : Cell 109 644 10 12 17 false 32701 :=
  at109p10l12batch0Ok.1

theorem at109p10l12m17r32704 : Cell 109 644 10 12 17 true 32704 :=
  at109p10l12batch0Ok.2.1

theorem at109p10l12m17r32703 : Cell 109 644 10 12 17 true 32703 :=
  at109p10l12batch0Ok.2.2.1

private def at109p11l12batch0 : List Branch :=
  [⟨16, false, 32701, [], 0x0c55⟩,
   ⟨16, true, 32704, [], 0x0c58124f0000⟩,
   ⟨16, true, 32703, [], 0x0c57⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p11l12batch0Ok : proved 109 644 11 12 at109p11l12batch0 := by
  apply History.verify_sound (p := prefix11p12u109) prefix11p12u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at109p11l12a17r32701 : Cell 109 644 11 12 17 false 32701 :=
  at109p11l12batch0Ok.1

theorem at109p11l12m17r32704 : Cell 109 644 11 12 17 true 32704 :=
  at109p11l12batch0Ok.2.1

theorem at109p11l12m17r32703 : Cell 109 644 11 12 17 true 32703 :=
  at109p11l12batch0Ok.2.2.1

private def at109p5l11batch0 : List Branch :=
  [⟨16, false, 32704, [], 0x0e56⟩,
   ⟨16, false, 32700, [], 0x0c56⟩,
   ⟨16, false, 32702, [], 0x0c57⟩,
   ⟨16, false, 32705, [], 0x0d56⟩,
   ⟨16, false, 32703, [], 0x0d57⟩,
   ⟨16, true, 32700, [], 0x0c57⟩,
   ⟨16, true, 32706, [], 0x0c56⟩,
   ⟨16, true, 32702, [], 0x0d57⟩,
   ⟨16, true, 32705, [], 0x0e56⟩,
   ⟨16, true, 32701, [], 0x0e56⟩,
   ⟨16, true, 32699, [], 0x0c56⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p5l11batch0Ok : proved 109 644 5 11 at109p5l11batch0 := by
  apply History.verify_sound (p := prefix5p11u109) prefix5p11u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at109p5l11a17r32704 : Cell 109 644 5 11 17 false 32704 :=
  at109p5l11batch0Ok.1

theorem at109p5l11a17r32700 : Cell 109 644 5 11 17 false 32700 :=
  at109p5l11batch0Ok.2.1

theorem at109p5l11a17r32702 : Cell 109 644 5 11 17 false 32702 :=
  at109p5l11batch0Ok.2.2.1

theorem at109p5l11a17r32705 : Cell 109 644 5 11 17 false 32705 :=
  at109p5l11batch0Ok.2.2.2.1

theorem at109p5l11a17r32703 : Cell 109 644 5 11 17 false 32703 :=
  at109p5l11batch0Ok.2.2.2.2.1

theorem at109p5l11m17r32700 : Cell 109 644 5 11 17 true 32700 :=
  at109p5l11batch0Ok.2.2.2.2.2.1

theorem at109p5l11m17r32706 : Cell 109 644 5 11 17 true 32706 :=
  at109p5l11batch0Ok.2.2.2.2.2.2.1

theorem at109p5l11m17r32702 : Cell 109 644 5 11 17 true 32702 :=
  at109p5l11batch0Ok.2.2.2.2.2.2.2.1

theorem at109p5l11m17r32705 : Cell 109 644 5 11 17 true 32705 :=
  at109p5l11batch0Ok.2.2.2.2.2.2.2.2.1

theorem at109p5l11m17r32701 : Cell 109 644 5 11 17 true 32701 :=
  at109p5l11batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at109p5l11m17r32699 : Cell 109 644 5 11 17 true 32699 :=
  at109p5l11batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at109p5l11a17r32701 : Cell 109 644 5 11 17 false 32701 :=
  (Cell.halves (i := 5) (l := 11) at109p10l12a17r32701 at109p11l12a17r32701)

theorem at109p5l11m17r32704 : Cell 109 644 5 11 17 true 32704 :=
  (Cell.halves (i := 5) (l := 11) at109p10l12m17r32704 at109p11l12m17r32704)

theorem at109p5l11m17r32703 : Cell 109 644 5 11 17 true 32703 :=
  (Cell.halves (i := 5) (l := 11) at109p10l12m17r32703 at109p11l12m17r32703)

end CollatzLocal.Narrow.TwinClaim
end
