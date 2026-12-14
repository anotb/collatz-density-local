module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAS
public import Level.Count.Angles.PrefixAX
public import Level.Count.Angles.PrefixR
public import Level.Count.Angles.PrefixBM
public import Level.Count.Angles.PrefixBO
public import Level.Count.Angles.PrefixW

/-! # The unmarked estimate at binary skip 109 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at109p12l12batch0 : List Branch :=
  [⟨16, true, 32700, [], 0x0a5a155400000a5900000a5800000a580000⟩,
   ⟨16, true, 32702, [], 0x0c57⟩,
   ⟨16, true, 32699, [], 0x0a57⟩,
   ⟨16, true, 32703, [], 0x0c57⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p12l12batch0Ok : proved 109 644 12 12 at109p12l12batch0 := by
  apply History.verify_sound (p := prefix12p12u109) prefix12p12u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at109p12l12m17r32700 : Cell 109 644 12 12 17 true 32700 :=
  at109p12l12batch0Ok.1

theorem at109p12l12m17r32702 : Cell 109 644 12 12 17 true 32702 :=
  at109p12l12batch0Ok.2.1

theorem at109p12l12m17r32699 : Cell 109 644 12 12 17 true 32699 :=
  at109p12l12batch0Ok.2.2.1

theorem at109p12l12m17r32703 : Cell 109 644 12 12 17 true 32703 :=
  at109p12l12batch0Ok.2.2.2.1

private def at109p13l12batch0 : List Branch :=
  [⟨16, true, 32700, [], 0x0b57⟩,
   ⟨16, true, 32702, [], 0x0c58135500000c580000⟩,
   ⟨16, true, 32699, [], 0x0c54⟩,
   ⟨16, true, 32703, [], 0x0d56⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p13l12batch0Ok : proved 109 644 13 12 at109p13l12batch0 := by
  apply History.verify_sound (p := prefix13p12u109) prefix13p12u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at109p13l12m17r32700 : Cell 109 644 13 12 17 true 32700 :=
  at109p13l12batch0Ok.1

theorem at109p13l12m17r32702 : Cell 109 644 13 12 17 true 32702 :=
  at109p13l12batch0Ok.2.1

theorem at109p13l12m17r32699 : Cell 109 644 13 12 17 true 32699 :=
  at109p13l12batch0Ok.2.2.1

theorem at109p13l12m17r32703 : Cell 109 644 13 12 17 true 32703 :=
  at109p13l12batch0Ok.2.2.2.1

private def at109p6l11batch0 : List Branch :=
  [⟨16, false, 32704, [], 0x0c57⟩,
   ⟨16, false, 32702, [], 0x0c56⟩,
   ⟨16, false, 32705, [], 0x0c57⟩,
   ⟨16, false, 32701, [], 0x0c57⟩,
   ⟨16, false, 32699, [], 0x0b56⟩,
   ⟨16, false, 32703, [], 0x0d56⟩,
   ⟨16, true, 32704, [], 0x0e57⟩,
   ⟨16, true, 32706, [], 0x0c57⟩,
   ⟨16, true, 32698, [], 0x0b57⟩,
   ⟨16, true, 32705, [], 0x0d57⟩,
   ⟨16, true, 32701, [], 0x0c57⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p6l11batch0Ok : proved 109 644 6 11 at109p6l11batch0 := by
  apply History.verify_sound (p := prefix6p11u109) prefix6p11u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at109p6l11a17r32704 : Cell 109 644 6 11 17 false 32704 :=
  at109p6l11batch0Ok.1

theorem at109p6l11a17r32702 : Cell 109 644 6 11 17 false 32702 :=
  at109p6l11batch0Ok.2.1

theorem at109p6l11a17r32705 : Cell 109 644 6 11 17 false 32705 :=
  at109p6l11batch0Ok.2.2.1

theorem at109p6l11a17r32701 : Cell 109 644 6 11 17 false 32701 :=
  at109p6l11batch0Ok.2.2.2.1

theorem at109p6l11a17r32699 : Cell 109 644 6 11 17 false 32699 :=
  at109p6l11batch0Ok.2.2.2.2.1

theorem at109p6l11a17r32703 : Cell 109 644 6 11 17 false 32703 :=
  at109p6l11batch0Ok.2.2.2.2.2.1

theorem at109p6l11m17r32704 : Cell 109 644 6 11 17 true 32704 :=
  at109p6l11batch0Ok.2.2.2.2.2.2.1

theorem at109p6l11m17r32706 : Cell 109 644 6 11 17 true 32706 :=
  at109p6l11batch0Ok.2.2.2.2.2.2.2.1

theorem at109p6l11m17r32698 : Cell 109 644 6 11 17 true 32698 :=
  at109p6l11batch0Ok.2.2.2.2.2.2.2.2.1

theorem at109p6l11m17r32705 : Cell 109 644 6 11 17 true 32705 :=
  at109p6l11batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at109p6l11m17r32701 : Cell 109 644 6 11 17 true 32701 :=
  at109p6l11batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at109p6l11m17r32700 : Cell 109 644 6 11 17 true 32700 :=
  (Cell.halves (i := 6) (l := 11) at109p12l12m17r32700 at109p13l12m17r32700)

theorem at109p6l11m17r32702 : Cell 109 644 6 11 17 true 32702 :=
  (Cell.halves (i := 6) (l := 11) at109p12l12m17r32702 at109p13l12m17r32702)

theorem at109p6l11m17r32699 : Cell 109 644 6 11 17 true 32699 :=
  (Cell.halves (i := 6) (l := 11) at109p12l12m17r32699 at109p13l12m17r32699)

theorem at109p6l11m17r32703 : Cell 109 644 6 11 17 true 32703 :=
  (Cell.halves (i := 6) (l := 11) at109p12l12m17r32703 at109p13l12m17r32703)

private def at109p14l12batch0 : List Branch :=
  [⟨16, true, 32698, [], 0x0a59145200000a5900000a580000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p14l12batch0Ok : proved 109 644 14 12 at109p14l12batch0 := by
  apply History.verify_sound (p := prefix14p12u109) prefix14p12u109Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at109p14l12m17r32698 : Cell 109 644 14 12 17 true 32698 :=
  at109p14l12batch0Ok.1

private def at109p15l12batch0 : List Branch :=
  [⟨16, true, 32698, [], 0x0a57⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p15l12batch0Ok : proved 109 644 15 12 at109p15l12batch0 := by
  apply History.verify_sound (p := prefix15p12u109) prefix15p12u109Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at109p15l12m17r32698 : Cell 109 644 15 12 17 true 32698 :=
  at109p15l12batch0Ok.1

private def at109p7l11batch0 : List Branch :=
  [⟨16, false, 32704, [], 0x0d56⟩,
   ⟨16, false, 32702, [], 0x0e55⟩,
   ⟨16, false, 32705, [], 0x0d55⟩,
   ⟨16, false, 32701, [], 0x0c56⟩,
   ⟨16, false, 32699, [], 0x0c54⟩,
   ⟨16, false, 32703, [], 0x0d56⟩,
   ⟨16, true, 32704, [], 0x0f56⟩,
   ⟨16, true, 32700, [], 0x0c56⟩,
   ⟨16, true, 32706, [], 0x0e52⟩,
   ⟨16, true, 32702, [], 0x0c57⟩,
   ⟨16, true, 32705, [], 0x0e55⟩,
   ⟨16, true, 32701, [], 0x0d56⟩,
   ⟨16, true, 32699, [], 0x0b57⟩,
   ⟨16, true, 32703, [], 0x0d57⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p7l11batch0Ok : proved 109 644 7 11 at109p7l11batch0 := by
  apply History.verify_sound (p := prefix7p11u109) prefix7p11u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at109p7l11a17r32704 : Cell 109 644 7 11 17 false 32704 :=
  at109p7l11batch0Ok.1

theorem at109p7l11a17r32702 : Cell 109 644 7 11 17 false 32702 :=
  at109p7l11batch0Ok.2.1

theorem at109p7l11a17r32705 : Cell 109 644 7 11 17 false 32705 :=
  at109p7l11batch0Ok.2.2.1

theorem at109p7l11a17r32701 : Cell 109 644 7 11 17 false 32701 :=
  at109p7l11batch0Ok.2.2.2.1

theorem at109p7l11a17r32699 : Cell 109 644 7 11 17 false 32699 :=
  at109p7l11batch0Ok.2.2.2.2.1

theorem at109p7l11a17r32703 : Cell 109 644 7 11 17 false 32703 :=
  at109p7l11batch0Ok.2.2.2.2.2.1

theorem at109p7l11m17r32704 : Cell 109 644 7 11 17 true 32704 :=
  at109p7l11batch0Ok.2.2.2.2.2.2.1

theorem at109p7l11m17r32700 : Cell 109 644 7 11 17 true 32700 :=
  at109p7l11batch0Ok.2.2.2.2.2.2.2.1

theorem at109p7l11m17r32706 : Cell 109 644 7 11 17 true 32706 :=
  at109p7l11batch0Ok.2.2.2.2.2.2.2.2.1

theorem at109p7l11m17r32702 : Cell 109 644 7 11 17 true 32702 :=
  at109p7l11batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at109p7l11m17r32705 : Cell 109 644 7 11 17 true 32705 :=
  at109p7l11batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at109p7l11m17r32701 : Cell 109 644 7 11 17 true 32701 :=
  at109p7l11batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p7l11m17r32699 : Cell 109 644 7 11 17 true 32699 :=
  at109p7l11batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p7l11m17r32703 : Cell 109 644 7 11 17 true 32703 :=
  at109p7l11batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p7l11m17r32698 : Cell 109 644 7 11 17 true 32698 :=
  (Cell.halves (i := 7) (l := 11) at109p14l12m17r32698 at109p15l12m17r32698)

end CollatzLocal.Narrow.TwinClaim
end
