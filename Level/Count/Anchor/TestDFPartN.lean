module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBP
public import Level.Count.Angles.PrefixAB
public import Level.Count.Angles.PrefixBS
public import Level.Count.Angles.PrefixBU
public import Level.Count.Angles.PrefixAK

/-! # The unmarked estimate at binary skip 109 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at109p16l12batch0 : List Branch :=
  [⟨16, true, 32701, [], 0x0b57⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p16l12batch0Ok : proved 109 644 16 12 at109p16l12batch0 := by
  apply History.verify_sound (p := prefix16p12u109) prefix16p12u109Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at109p16l12m17r32701 : Cell 109 644 16 12 17 true 32701 :=
  at109p16l12batch0Ok.1

private def at109p17l12batch0 : List Branch :=
  [⟨16, true, 32701, [], 0x0d55⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p17l12batch0Ok : proved 109 644 17 12 at109p17l12batch0 := by
  apply History.verify_sound (p := prefix17p12u109) prefix17p12u109Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at109p17l12m17r32701 : Cell 109 644 17 12 17 true 32701 :=
  at109p17l12batch0Ok.1

private def at109p8l11batch0 : List Branch :=
  [⟨16, false, 32704, [], 0x0e55⟩,
   ⟨16, false, 32700, [], 0x0d54⟩,
   ⟨16, false, 32702, [], 0x0c57⟩,
   ⟨16, false, 32703, [], 0x0c57⟩,
   ⟨16, true, 32704, [], 0x0e56⟩,
   ⟨16, true, 32702, [], 0x0d56⟩,
   ⟨16, true, 32705, [], 0x0e56⟩,
   ⟨16, true, 32703, [], 0x0e56⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p8l11batch0Ok : proved 109 644 8 11 at109p8l11batch0 := by
  apply History.verify_sound (p := prefix8p11u109) prefix8p11u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at109p8l11a17r32704 : Cell 109 644 8 11 17 false 32704 :=
  at109p8l11batch0Ok.1

theorem at109p8l11a17r32700 : Cell 109 644 8 11 17 false 32700 :=
  at109p8l11batch0Ok.2.1

theorem at109p8l11a17r32702 : Cell 109 644 8 11 17 false 32702 :=
  at109p8l11batch0Ok.2.2.1

theorem at109p8l11a17r32703 : Cell 109 644 8 11 17 false 32703 :=
  at109p8l11batch0Ok.2.2.2.1

theorem at109p8l11m17r32704 : Cell 109 644 8 11 17 true 32704 :=
  at109p8l11batch0Ok.2.2.2.2.1

theorem at109p8l11m17r32702 : Cell 109 644 8 11 17 true 32702 :=
  at109p8l11batch0Ok.2.2.2.2.2.1

theorem at109p8l11m17r32705 : Cell 109 644 8 11 17 true 32705 :=
  at109p8l11batch0Ok.2.2.2.2.2.2.1

theorem at109p8l11m17r32703 : Cell 109 644 8 11 17 true 32703 :=
  at109p8l11batch0Ok.2.2.2.2.2.2.2.1

theorem at109p8l11m17r32701 : Cell 109 644 8 11 17 true 32701 :=
  (Cell.halves (i := 8) (l := 11) at109p16l12m17r32701 at109p17l12m17r32701)

private def at109p18l12batch0 : List Branch :=
  [⟨16, false, 32703, [], 0x0b59144f0000134f0000124f0000⟩,
   ⟨16, true, 32703, [], 0x0c57⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p18l12batch0Ok : proved 109 644 18 12 at109p18l12batch0 := by
  apply History.verify_sound (p := prefix18p12u109) prefix18p12u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at109p18l12a17r32703 : Cell 109 644 18 12 17 false 32703 :=
  at109p18l12batch0Ok.1

theorem at109p18l12m17r32703 : Cell 109 644 18 12 17 true 32703 :=
  at109p18l12batch0Ok.2.1

private def at109p19l12batch0 : List Branch :=
  [⟨16, false, 32703, [], 0x0b57⟩,
   ⟨16, true, 32703, [], 0x0e55⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p19l12batch0Ok : proved 109 644 19 12 at109p19l12batch0 := by
  apply History.verify_sound (p := prefix19p12u109) prefix19p12u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at109p19l12a17r32703 : Cell 109 644 19 12 17 false 32703 :=
  at109p19l12batch0Ok.1

theorem at109p19l12m17r32703 : Cell 109 644 19 12 17 true 32703 :=
  at109p19l12batch0Ok.2.1

private def at109p9l11batch0 : List Branch :=
  [⟨16, false, 32704, [], 0x0c57⟩,
   ⟨16, false, 32700, [], 0x0a57⟩,
   ⟨16, false, 32702, [], 0x0c56⟩,
   ⟨16, true, 32704, [], 0x0d57⟩,
   ⟨16, true, 32702, [], 0x0d56⟩,
   ⟨16, true, 32705, [], 0x0c57⟩,
   ⟨16, true, 32701, [], 0x0c57⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p9l11batch0Ok : proved 109 644 9 11 at109p9l11batch0 := by
  apply History.verify_sound (p := prefix9p11u109) prefix9p11u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at109p9l11a17r32704 : Cell 109 644 9 11 17 false 32704 :=
  at109p9l11batch0Ok.1

theorem at109p9l11a17r32700 : Cell 109 644 9 11 17 false 32700 :=
  at109p9l11batch0Ok.2.1

theorem at109p9l11a17r32702 : Cell 109 644 9 11 17 false 32702 :=
  at109p9l11batch0Ok.2.2.1

theorem at109p9l11m17r32704 : Cell 109 644 9 11 17 true 32704 :=
  at109p9l11batch0Ok.2.2.2.1

theorem at109p9l11m17r32702 : Cell 109 644 9 11 17 true 32702 :=
  at109p9l11batch0Ok.2.2.2.2.1

theorem at109p9l11m17r32705 : Cell 109 644 9 11 17 true 32705 :=
  at109p9l11batch0Ok.2.2.2.2.2.1

theorem at109p9l11m17r32701 : Cell 109 644 9 11 17 true 32701 :=
  at109p9l11batch0Ok.2.2.2.2.2.2.1

theorem at109p9l11a17r32703 : Cell 109 644 9 11 17 false 32703 :=
  (Cell.halves (i := 9) (l := 11) at109p18l12a17r32703 at109p19l12a17r32703)

theorem at109p9l11m17r32703 : Cell 109 644 9 11 17 true 32703 :=
  (Cell.halves (i := 9) (l := 11) at109p18l12m17r32703 at109p19l12m17r32703)

end CollatzLocal.Narrow.TwinClaim
end
