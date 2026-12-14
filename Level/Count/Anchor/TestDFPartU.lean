module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAX
public import Level.Count.Angles.PrefixBC
public import Level.Count.Angles.PrefixAF
public import Level.Count.Angles.PrefixBS
public import Level.Count.Angles.PrefixCC
public import Level.Count.Angles.PrefixCF
public import Level.Count.Angles.PrefixBU

/-! # The unmarked estimate at binary skip 109 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at109p16l11batch0 : List Branch :=
  [⟨16, false, 32702, [], 0x0b56⟩,
   ⟨16, true, 32704, [], 0x0d56⟩,
   ⟨16, true, 32702, [], 0x0d55⟩,
   ⟨16, true, 32705, [], 0x0e54⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p16l11batch0Ok : proved 109 644 16 11 at109p16l11batch0 := by
  apply History.verify_sound (p := prefix16p11u109) prefix16p11u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at109p16l11a17r32702 : Cell 109 644 16 11 17 false 32702 :=
  at109p16l11batch0Ok.1

theorem at109p16l11m17r32704 : Cell 109 644 16 11 17 true 32704 :=
  at109p16l11batch0Ok.2.1

theorem at109p16l11m17r32702 : Cell 109 644 16 11 17 true 32702 :=
  at109p16l11batch0Ok.2.2.1

theorem at109p16l11m17r32705 : Cell 109 644 16 11 17 true 32705 :=
  at109p16l11batch0Ok.2.2.2.1

private def at109p17l11batch0 : List Branch :=
  [⟨16, false, 32702, [], 0x0c54⟩,
   ⟨16, true, 32704, [], 0x0c57⟩,
   ⟨16, true, 32702, [], 0x0c56⟩,
   ⟨16, true, 32705, [], 0x0c57⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p17l11batch0Ok : proved 109 644 17 11 at109p17l11batch0 := by
  apply History.verify_sound (p := prefix17p11u109) prefix17p11u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at109p17l11a17r32702 : Cell 109 644 17 11 17 false 32702 :=
  at109p17l11batch0Ok.1

theorem at109p17l11m17r32704 : Cell 109 644 17 11 17 true 32704 :=
  at109p17l11batch0Ok.2.1

theorem at109p17l11m17r32702 : Cell 109 644 17 11 17 true 32702 :=
  at109p17l11batch0Ok.2.2.1

theorem at109p17l11m17r32705 : Cell 109 644 17 11 17 true 32705 :=
  at109p17l11batch0Ok.2.2.2.1

private def at109p8l10batch0 : List Branch :=
  [⟨16, false, 32704, [], 0x0c56⟩,
   ⟨16, false, 32705, [], 0x0d55⟩,
   ⟨16, false, 32703, [], 0x0c56⟩,
   ⟨16, true, 32706, [], 0x0e55⟩,
   ⟨16, true, 32701, [], 0x0c56⟩,
   ⟨16, true, 32703, [], 0x0e56⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p8l10batch0Ok : proved 109 644 8 10 at109p8l10batch0 := by
  apply History.verify_sound (p := prefix8p10u109) prefix8p10u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at109p8l10a17r32704 : Cell 109 644 8 10 17 false 32704 :=
  at109p8l10batch0Ok.1

theorem at109p8l10a17r32705 : Cell 109 644 8 10 17 false 32705 :=
  at109p8l10batch0Ok.2.1

theorem at109p8l10a17r32703 : Cell 109 644 8 10 17 false 32703 :=
  at109p8l10batch0Ok.2.2.1

theorem at109p8l10m17r32706 : Cell 109 644 8 10 17 true 32706 :=
  at109p8l10batch0Ok.2.2.2.1

theorem at109p8l10m17r32701 : Cell 109 644 8 10 17 true 32701 :=
  at109p8l10batch0Ok.2.2.2.2.1

theorem at109p8l10m17r32703 : Cell 109 644 8 10 17 true 32703 :=
  at109p8l10batch0Ok.2.2.2.2.2.1

theorem at109p8l10a17r32702 : Cell 109 644 8 10 17 false 32702 :=
  (Cell.halves (i := 8) (l := 10) at109p16l11a17r32702 at109p17l11a17r32702)

theorem at109p8l10m17r32704 : Cell 109 644 8 10 17 true 32704 :=
  (Cell.halves (i := 8) (l := 10) at109p16l11m17r32704 at109p17l11m17r32704)

theorem at109p8l10m17r32702 : Cell 109 644 8 10 17 true 32702 :=
  (Cell.halves (i := 8) (l := 10) at109p16l11m17r32702 at109p17l11m17r32702)

theorem at109p8l10m17r32705 : Cell 109 644 8 10 17 true 32705 :=
  (Cell.halves (i := 8) (l := 10) at109p16l11m17r32705 at109p17l11m17r32705)

private def at109p36l12batch0 : List Branch :=
  [⟨16, true, 32701, [], 0x0a5a155300000a5900000a5900000a580000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p36l12batch0Ok : proved 109 644 36 12 at109p36l12batch0 := by
  apply History.verify_sound (p := (warm 36 12 109)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at109p36l12m17r32701 : Cell 109 644 36 12 17 true 32701 :=
  at109p36l12batch0Ok.1

private def at109p37l12batch0 : List Branch :=
  [⟨16, true, 32701, [], 0x0a57⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p37l12batch0Ok : proved 109 644 37 12 at109p37l12batch0 := by
  apply History.verify_sound (p := (warm 37 12 109)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at109p37l12m17r32701 : Cell 109 644 37 12 17 true 32701 :=
  at109p37l12batch0Ok.1

private def at109p18l11batch0 : List Branch :=
  [⟨16, true, 32703, [], 0x0c56⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p18l11batch0Ok : proved 109 644 18 11 at109p18l11batch0 := by
  apply History.verify_sound (p := prefix18p11u109) prefix18p11u109Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at109p18l11m17r32703 : Cell 109 644 18 11 17 true 32703 :=
  at109p18l11batch0Ok.1

theorem at109p18l11m17r32701 : Cell 109 644 18 11 17 true 32701 :=
  (Cell.halves (i := 18) (l := 11) at109p36l12m17r32701 at109p37l12m17r32701)

private def at109p38l12batch0 : List Branch :=
  [⟨16, true, 32703, [], 0x0b57⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p38l12batch0Ok : proved 109 644 38 12 at109p38l12batch0 := by
  apply History.verify_sound (p := prefix38p12u109) prefix38p12u109Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at109p38l12m17r32703 : Cell 109 644 38 12 17 true 32703 :=
  at109p38l12batch0Ok.1

private def at109p39l12batch0 : List Branch :=
  [⟨16, true, 32703, [], 0x0d54⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p39l12batch0Ok : proved 109 644 39 12 at109p39l12batch0 := by
  apply History.verify_sound (p := prefix39p12u109) prefix39p12u109Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at109p39l12m17r32703 : Cell 109 644 39 12 17 true 32703 :=
  at109p39l12batch0Ok.1

private def at109p19l11batch0 : List Branch :=
  [⟨16, true, 32701, [], 0x0b56⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p19l11batch0Ok : proved 109 644 19 11 at109p19l11batch0 := by
  apply History.verify_sound (p := prefix19p11u109) prefix19p11u109Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at109p19l11m17r32701 : Cell 109 644 19 11 17 true 32701 :=
  at109p19l11batch0Ok.1

theorem at109p19l11m17r32703 : Cell 109 644 19 11 17 true 32703 :=
  (Cell.halves (i := 19) (l := 11) at109p38l12m17r32703 at109p39l12m17r32703)

end CollatzLocal.Narrow.TwinClaim
end
