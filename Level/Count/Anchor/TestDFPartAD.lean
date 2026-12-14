module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBB
public import Level.Count.Angles.PrefixAE
public import Level.Count.Anchor.TestDFPartAC

/-! # The unmarked estimate at binary skip 109 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at109p68l12batch0 : List Branch :=
  [⟨16, true, 32703, [], 0x0a58124e0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p68l12batch0Ok : proved 109 644 68 12 at109p68l12batch0 := by
  apply History.verify_sound (p := (warm 68 12 109)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at109p68l12m17r32703 : Cell 109 644 68 12 17 true 32703 :=
  at109p68l12batch0Ok.1

private def at109p69l12batch0 : List Branch :=
  [⟨16, true, 32703, [], 0x0a57⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p69l12batch0Ok : proved 109 644 69 12 at109p69l12batch0 := by
  apply History.verify_sound (p := (warm 69 12 109)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at109p69l12m17r32703 : Cell 109 644 69 12 17 true 32703 :=
  at109p69l12batch0Ok.1

private def at109p35l11batch0 : List Branch :=
  [⟨16, true, 32703, [], 0x0b56⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p35l11batch0Ok : proved 109 644 35 11 at109p35l11batch0 := by
  apply History.verify_sound (p := (warm 35 11 109)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at109p35l11m17r32703 : Cell 109 644 35 11 17 true 32703 :=
  at109p35l11batch0Ok.1

private def at109p17l10batch0 : List Branch :=
  [⟨16, false, 32702, [], 0x0a56⟩,
   ⟨16, true, 32704, [], 0x0c55⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p17l10batch0Ok : proved 109 644 17 10 at109p17l10batch0 := by
  apply History.verify_sound (p := prefix17p10u109) prefix17p10u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at109p17l10a17r32702 : Cell 109 644 17 10 17 false 32702 :=
  at109p17l10batch0Ok.1

theorem at109p17l10m17r32704 : Cell 109 644 17 10 17 true 32704 :=
  at109p17l10batch0Ok.2.1

theorem at109p17l10m17r32703 : Cell 109 644 17 10 17 true 32703 :=
  (Cell.halves (i := 17) (l := 10) (Cell.halves (i := 34) (l := 11) at109p68l12m17r32703 at109p69l12m17r32703) at109p35l11m17r32703)

private def at109p8l9batch0 : List Branch :=
  [⟨16, false, 32704, [], 0x0d55⟩,
   ⟨16, false, 32700, [], 0x0b55⟩,
   ⟨16, false, 32706, [], 0x0b56⟩,
   ⟨16, false, 32705, [], 0x0c56⟩,
   ⟨16, false, 32701, [], 0x0b55⟩,
   ⟨16, false, 32703, [], 0x0c55⟩,
   ⟨16, true, 32700, [], 0x0c54⟩,
   ⟨16, true, 32706, [], 0x0d56⟩,
   ⟨16, true, 32702, [], 0x0e55⟩,
   ⟨16, true, 32705, [], 0x0e56⟩,
   ⟨16, true, 32701, [], 0x0e54⟩,
   ⟨16, true, 32707, [], 0x0c54⟩,
   ⟨16, true, 32699, [], 0x0b54⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p8l9batch0Ok : proved 109 644 8 9 at109p8l9batch0 := by
  apply History.verify_sound (p := prefix8p9u109) prefix8p9u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at109p8l9a17r32704 : Cell 109 644 8 9 17 false 32704 :=
  at109p8l9batch0Ok.1

theorem at109p8l9a17r32700 : Cell 109 644 8 9 17 false 32700 :=
  at109p8l9batch0Ok.2.1

theorem at109p8l9a17r32706 : Cell 109 644 8 9 17 false 32706 :=
  at109p8l9batch0Ok.2.2.1

theorem at109p8l9a17r32705 : Cell 109 644 8 9 17 false 32705 :=
  at109p8l9batch0Ok.2.2.2.1

theorem at109p8l9a17r32701 : Cell 109 644 8 9 17 false 32701 :=
  at109p8l9batch0Ok.2.2.2.2.1

theorem at109p8l9a17r32703 : Cell 109 644 8 9 17 false 32703 :=
  at109p8l9batch0Ok.2.2.2.2.2.1

theorem at109p8l9m17r32700 : Cell 109 644 8 9 17 true 32700 :=
  at109p8l9batch0Ok.2.2.2.2.2.2.1

theorem at109p8l9m17r32706 : Cell 109 644 8 9 17 true 32706 :=
  at109p8l9batch0Ok.2.2.2.2.2.2.2.1

theorem at109p8l9m17r32702 : Cell 109 644 8 9 17 true 32702 :=
  at109p8l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at109p8l9m17r32705 : Cell 109 644 8 9 17 true 32705 :=
  at109p8l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at109p8l9m17r32701 : Cell 109 644 8 9 17 true 32701 :=
  at109p8l9batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at109p8l9m17r32707 : Cell 109 644 8 9 17 true 32707 :=
  at109p8l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p8l9m17r32699 : Cell 109 644 8 9 17 true 32699 :=
  at109p8l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p8l9a17r32702 : Cell 109 644 8 9 17 false 32702 :=
  (Cell.halves (i := 8) (l := 9) at109p16l10a17r32702 at109p17l10a17r32702)

theorem at109p8l9m17r32704 : Cell 109 644 8 9 17 true 32704 :=
  (Cell.halves (i := 8) (l := 9) at109p16l10m17r32704 at109p17l10m17r32704)

theorem at109p8l9m17r32703 : Cell 109 644 8 9 17 true 32703 :=
  (Cell.halves (i := 8) (l := 9) at109p16l10m17r32703 at109p17l10m17r32703)

end CollatzLocal.Narrow.TwinClaim
end
