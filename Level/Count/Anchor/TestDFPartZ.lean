module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBI
public import Level.Count.Angles.PrefixBK

/-! # The unmarked estimate at binary skip 109 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at109p24l11batch0 : List Branch :=
  [⟨16, true, 32702, [], 0x0b56⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p24l11batch0Ok : proved 109 644 24 11 at109p24l11batch0 := by
  apply History.verify_sound (p := (warm 24 11 109)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at109p24l11m17r32702 : Cell 109 644 24 11 17 true 32702 :=
  at109p24l11batch0Ok.1

private def at109p25l11batch0 : List Branch :=
  [⟨16, true, 32702, [], 0x0c54⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p25l11batch0Ok : proved 109 644 25 11 at109p25l11batch0 := by
  apply History.verify_sound (p := (warm 25 11 109)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at109p25l11m17r32702 : Cell 109 644 25 11 17 true 32702 :=
  at109p25l11batch0Ok.1

private def at109p12l10batch0 : List Branch :=
  [⟨16, false, 32705, [], 0x0b56⟩,
   ⟨16, false, 32701, [], 0x0c53⟩,
   ⟨16, true, 32704, [], 0x0e55⟩,
   ⟨16, true, 32706, [], 0x0c56⟩,
   ⟨16, true, 32705, [], 0x0d56⟩,
   ⟨16, true, 32703, [], 0x0e55⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p12l10batch0Ok : proved 109 644 12 10 at109p12l10batch0 := by
  apply History.verify_sound (p := prefix12p10u109) prefix12p10u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at109p12l10a17r32705 : Cell 109 644 12 10 17 false 32705 :=
  at109p12l10batch0Ok.1

theorem at109p12l10a17r32701 : Cell 109 644 12 10 17 false 32701 :=
  at109p12l10batch0Ok.2.1

theorem at109p12l10m17r32704 : Cell 109 644 12 10 17 true 32704 :=
  at109p12l10batch0Ok.2.2.1

theorem at109p12l10m17r32706 : Cell 109 644 12 10 17 true 32706 :=
  at109p12l10batch0Ok.2.2.2.1

theorem at109p12l10m17r32705 : Cell 109 644 12 10 17 true 32705 :=
  at109p12l10batch0Ok.2.2.2.2.1

theorem at109p12l10m17r32703 : Cell 109 644 12 10 17 true 32703 :=
  at109p12l10batch0Ok.2.2.2.2.2.1

theorem at109p12l10m17r32702 : Cell 109 644 12 10 17 true 32702 :=
  (Cell.halves (i := 12) (l := 10) at109p24l11m17r32702 at109p25l11m17r32702)

private def at109p13l10batch0 : List Branch :=
  [⟨16, false, 32705, [], 0x0c54⟩,
   ⟨16, false, 32701, [], 0x0a56⟩,
   ⟨16, true, 32704, [], 0x0d56⟩,
   ⟨16, true, 32706, [], 0x0c55⟩,
   ⟨16, true, 32702, [], 0x0c56⟩,
   ⟨16, true, 32705, [], 0x0e55⟩,
   ⟨16, true, 32703, [], 0x0c56⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p13l10batch0Ok : proved 109 644 13 10 at109p13l10batch0 := by
  apply History.verify_sound (p := prefix13p10u109) prefix13p10u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at109p13l10a17r32705 : Cell 109 644 13 10 17 false 32705 :=
  at109p13l10batch0Ok.1

theorem at109p13l10a17r32701 : Cell 109 644 13 10 17 false 32701 :=
  at109p13l10batch0Ok.2.1

theorem at109p13l10m17r32704 : Cell 109 644 13 10 17 true 32704 :=
  at109p13l10batch0Ok.2.2.1

theorem at109p13l10m17r32706 : Cell 109 644 13 10 17 true 32706 :=
  at109p13l10batch0Ok.2.2.2.1

theorem at109p13l10m17r32702 : Cell 109 644 13 10 17 true 32702 :=
  at109p13l10batch0Ok.2.2.2.2.1

theorem at109p13l10m17r32705 : Cell 109 644 13 10 17 true 32705 :=
  at109p13l10batch0Ok.2.2.2.2.2.1

theorem at109p13l10m17r32703 : Cell 109 644 13 10 17 true 32703 :=
  at109p13l10batch0Ok.2.2.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
