module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBV
public import Level.Count.Angles.PrefixAK
public import Level.Count.Angles.PrefixBX
public import Level.Count.Angles.PrefixAS

/-! # The unmarked estimate at binary skip 109 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at109p20l12batch0 : List Branch :=
  [⟨16, true, 32704, [], 0x0e55⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p20l12batch0Ok : proved 109 644 20 12 at109p20l12batch0 := by
  apply History.verify_sound (p := prefix20p12u109) prefix20p12u109Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at109p20l12m17r32704 : Cell 109 644 20 12 17 true 32704 :=
  at109p20l12batch0Ok.1

private def at109p21l12batch0 : List Branch :=
  [⟨16, true, 32704, [], 0x0c58⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p21l12batch0Ok : proved 109 644 21 12 at109p21l12batch0 := by
  apply History.verify_sound (p := prefix21p12u109) prefix21p12u109Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at109p21l12m17r32704 : Cell 109 644 21 12 17 true 32704 :=
  at109p21l12batch0Ok.1

private def at109p10l11batch0 : List Branch :=
  [⟨16, false, 32704, [], 0x0c56⟩,
   ⟨16, false, 32701, [], 0x0d54⟩,
   ⟨16, false, 32703, [], 0x0c57⟩,
   ⟨16, true, 32700, [], 0x0c55⟩,
   ⟨16, true, 32702, [], 0x0c57⟩,
   ⟨16, true, 32705, [], 0x0d56⟩,
   ⟨16, true, 32703, [], 0x0d57⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p10l11batch0Ok : proved 109 644 10 11 at109p10l11batch0 := by
  apply History.verify_sound (p := prefix10p11u109) prefix10p11u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at109p10l11a17r32704 : Cell 109 644 10 11 17 false 32704 :=
  at109p10l11batch0Ok.1

theorem at109p10l11a17r32701 : Cell 109 644 10 11 17 false 32701 :=
  at109p10l11batch0Ok.2.1

theorem at109p10l11a17r32703 : Cell 109 644 10 11 17 false 32703 :=
  at109p10l11batch0Ok.2.2.1

theorem at109p10l11m17r32700 : Cell 109 644 10 11 17 true 32700 :=
  at109p10l11batch0Ok.2.2.2.1

theorem at109p10l11m17r32702 : Cell 109 644 10 11 17 true 32702 :=
  at109p10l11batch0Ok.2.2.2.2.1

theorem at109p10l11m17r32705 : Cell 109 644 10 11 17 true 32705 :=
  at109p10l11batch0Ok.2.2.2.2.2.1

theorem at109p10l11m17r32703 : Cell 109 644 10 11 17 true 32703 :=
  at109p10l11batch0Ok.2.2.2.2.2.2.1

theorem at109p10l11m17r32704 : Cell 109 644 10 11 17 true 32704 :=
  (Cell.halves (i := 10) (l := 11) at109p20l12m17r32704 at109p21l12m17r32704)

private def at109p22l12batch0 : List Branch :=
  [⟨16, true, 32702, [], 0x0b5812530000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p22l12batch0Ok : proved 109 644 22 12 at109p22l12batch0 := by
  apply History.verify_sound (p := prefix22p12u109) prefix22p12u109Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at109p22l12m17r32702 : Cell 109 644 22 12 17 true 32702 :=
  at109p22l12batch0Ok.1

private def at109p23l12batch0 : List Branch :=
  [⟨16, true, 32702, [], 0x0c57⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p23l12batch0Ok : proved 109 644 23 12 at109p23l12batch0 := by
  apply History.verify_sound (p := prefix23p12u109) prefix23p12u109Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at109p23l12m17r32702 : Cell 109 644 23 12 17 true 32702 :=
  at109p23l12batch0Ok.1

private def at109p11l11batch0 : List Branch :=
  [⟨16, false, 32704, [], 0x0c57⟩,
   ⟨16, false, 32701, [], 0x0b57⟩,
   ⟨16, false, 32703, [], 0x0c56⟩,
   ⟨16, true, 32704, [], 0x0d57⟩,
   ⟨16, true, 32700, [], 0x0b57⟩,
   ⟨16, true, 32705, [], 0x0c57⟩,
   ⟨16, true, 32703, [], 0x0d56⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p11l11batch0Ok : proved 109 644 11 11 at109p11l11batch0 := by
  apply History.verify_sound (p := prefix11p11u109) prefix11p11u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at109p11l11a17r32704 : Cell 109 644 11 11 17 false 32704 :=
  at109p11l11batch0Ok.1

theorem at109p11l11a17r32701 : Cell 109 644 11 11 17 false 32701 :=
  at109p11l11batch0Ok.2.1

theorem at109p11l11a17r32703 : Cell 109 644 11 11 17 false 32703 :=
  at109p11l11batch0Ok.2.2.1

theorem at109p11l11m17r32704 : Cell 109 644 11 11 17 true 32704 :=
  at109p11l11batch0Ok.2.2.2.1

theorem at109p11l11m17r32700 : Cell 109 644 11 11 17 true 32700 :=
  at109p11l11batch0Ok.2.2.2.2.1

theorem at109p11l11m17r32705 : Cell 109 644 11 11 17 true 32705 :=
  at109p11l11batch0Ok.2.2.2.2.2.1

theorem at109p11l11m17r32703 : Cell 109 644 11 11 17 true 32703 :=
  at109p11l11batch0Ok.2.2.2.2.2.2.1

theorem at109p11l11m17r32702 : Cell 109 644 11 11 17 true 32702 :=
  (Cell.halves (i := 11) (l := 11) at109p22l12m17r32702 at109p23l12m17r32702)

end CollatzLocal.Narrow.TwinClaim
end
