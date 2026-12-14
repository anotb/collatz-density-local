module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBR
public import Level.Count.Angles.PrefixBT
public import Level.Count.Angles.PrefixAI

/-! # The unmarked estimate at binary skip 109 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at109p18l10batch0 : List Branch :=
  [⟨16, true, 32704, [], 0x0c56⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p18l10batch0Ok : proved 109 644 18 10 at109p18l10batch0 := by
  apply History.verify_sound (p := prefix18p10u109) prefix18p10u109Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at109p18l10m17r32704 : Cell 109 644 18 10 17 true 32704 :=
  at109p18l10batch0Ok.1

private def at109p19l10batch0 : List Branch :=
  [⟨16, true, 32704, [], 0x0c55⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p19l10batch0Ok : proved 109 644 19 10 at109p19l10batch0 := by
  apply History.verify_sound (p := prefix19p10u109) prefix19p10u109Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at109p19l10m17r32704 : Cell 109 644 19 10 17 true 32704 :=
  at109p19l10batch0Ok.1

private def at109p9l9batch0 : List Branch :=
  [⟨16, false, 32704, [], 0x0c55⟩,
   ⟨16, false, 32700, [], 0x0b54⟩,
   ⟨16, false, 32706, [], 0x0c53⟩,
   ⟨16, false, 32702, [], 0x0c55⟩,
   ⟨16, false, 32705, [], 0x0c55⟩,
   ⟨16, false, 32701, [], 0x0b54⟩,
   ⟨16, false, 32703, [], 0x0c54⟩,
   ⟨16, true, 32700, [], 0x0b56⟩,
   ⟨16, true, 32706, [], 0x0e54⟩,
   ⟨16, true, 32702, [], 0x0c56⟩,
   ⟨16, true, 32705, [], 0x0e55⟩,
   ⟨16, true, 32701, [], 0x0c55⟩,
   ⟨16, true, 32707, [], 0x0b56⟩,
   ⟨16, true, 32699, [], 0x0a56⟩,
   ⟨16, true, 32703, [], 0x0e55⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p9l9batch0Ok : proved 109 644 9 9 at109p9l9batch0 := by
  apply History.verify_sound (p := prefix9p9u109) prefix9p9u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at109p9l9a17r32704 : Cell 109 644 9 9 17 false 32704 :=
  at109p9l9batch0Ok.1

theorem at109p9l9a17r32700 : Cell 109 644 9 9 17 false 32700 :=
  at109p9l9batch0Ok.2.1

theorem at109p9l9a17r32706 : Cell 109 644 9 9 17 false 32706 :=
  at109p9l9batch0Ok.2.2.1

theorem at109p9l9a17r32702 : Cell 109 644 9 9 17 false 32702 :=
  at109p9l9batch0Ok.2.2.2.1

theorem at109p9l9a17r32705 : Cell 109 644 9 9 17 false 32705 :=
  at109p9l9batch0Ok.2.2.2.2.1

theorem at109p9l9a17r32701 : Cell 109 644 9 9 17 false 32701 :=
  at109p9l9batch0Ok.2.2.2.2.2.1

theorem at109p9l9a17r32703 : Cell 109 644 9 9 17 false 32703 :=
  at109p9l9batch0Ok.2.2.2.2.2.2.1

theorem at109p9l9m17r32700 : Cell 109 644 9 9 17 true 32700 :=
  at109p9l9batch0Ok.2.2.2.2.2.2.2.1

theorem at109p9l9m17r32706 : Cell 109 644 9 9 17 true 32706 :=
  at109p9l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at109p9l9m17r32702 : Cell 109 644 9 9 17 true 32702 :=
  at109p9l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at109p9l9m17r32705 : Cell 109 644 9 9 17 true 32705 :=
  at109p9l9batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at109p9l9m17r32701 : Cell 109 644 9 9 17 true 32701 :=
  at109p9l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p9l9m17r32707 : Cell 109 644 9 9 17 true 32707 :=
  at109p9l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p9l9m17r32699 : Cell 109 644 9 9 17 true 32699 :=
  at109p9l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p9l9m17r32703 : Cell 109 644 9 9 17 true 32703 :=
  at109p9l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p9l9m17r32704 : Cell 109 644 9 9 17 true 32704 :=
  (Cell.halves (i := 9) (l := 9) at109p18l10m17r32704 at109p19l10m17r32704)

end CollatzLocal.Narrow.TwinClaim
end
