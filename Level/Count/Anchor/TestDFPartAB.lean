module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBL
public import Level.Count.Anchor.TestDFPartAA
public import Level.Count.Angles.PrefixBN

/-! # The unmarked estimate at binary skip 109 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at109p29l11batch0 : List Branch :=
  [⟨16, false, 32704, [], 0x0b56⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p29l11batch0Ok : proved 109 644 29 11 at109p29l11batch0 := by
  apply History.verify_sound (p := (warm 29 11 109)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at109p29l11a17r32704 : Cell 109 644 29 11 17 false 32704 :=
  at109p29l11batch0Ok.1

private def at109p14l10batch0 : List Branch :=
  [⟨16, true, 32704, [], 0x0e54⟩,
   ⟨16, true, 32702, [], 0x0c56⟩,
   ⟨16, true, 32705, [], 0x0c56⟩,
   ⟨16, true, 32703, [], 0x0d55⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p14l10batch0Ok : proved 109 644 14 10 at109p14l10batch0 := by
  apply History.verify_sound (p := prefix14p10u109) prefix14p10u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at109p14l10m17r32704 : Cell 109 644 14 10 17 true 32704 :=
  at109p14l10batch0Ok.1

theorem at109p14l10m17r32702 : Cell 109 644 14 10 17 true 32702 :=
  at109p14l10batch0Ok.2.1

theorem at109p14l10m17r32705 : Cell 109 644 14 10 17 true 32705 :=
  at109p14l10batch0Ok.2.2.1

theorem at109p14l10m17r32703 : Cell 109 644 14 10 17 true 32703 :=
  at109p14l10batch0Ok.2.2.2.1

theorem at109p14l10a17r32704 : Cell 109 644 14 10 17 false 32704 :=
  (Cell.halves (i := 14) (l := 10) at109p28l11a17r32704 at109p29l11a17r32704)

private def at109p15l10batch0 : List Branch :=
  [⟨16, false, 32704, [], 0x0b56⟩,
   ⟨16, true, 32704, [], 0x0c56⟩,
   ⟨16, true, 32702, [], 0x0c55⟩,
   ⟨16, true, 32705, [], 0x0d54⟩,
   ⟨16, true, 32703, [], 0x0c56⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p15l10batch0Ok : proved 109 644 15 10 at109p15l10batch0 := by
  apply History.verify_sound (p := prefix15p10u109) prefix15p10u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at109p15l10a17r32704 : Cell 109 644 15 10 17 false 32704 :=
  at109p15l10batch0Ok.1

theorem at109p15l10m17r32704 : Cell 109 644 15 10 17 true 32704 :=
  at109p15l10batch0Ok.2.1

theorem at109p15l10m17r32702 : Cell 109 644 15 10 17 true 32702 :=
  at109p15l10batch0Ok.2.2.1

theorem at109p15l10m17r32705 : Cell 109 644 15 10 17 true 32705 :=
  at109p15l10batch0Ok.2.2.2.1

theorem at109p15l10m17r32703 : Cell 109 644 15 10 17 true 32703 :=
  at109p15l10batch0Ok.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
