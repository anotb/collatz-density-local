module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAU
public import Level.Count.Angles.PrefixBZ
public import Level.Count.Angles.PrefixCA
public import Level.Count.Angles.PrefixAW

/-! # The unmarked estimate at binary skip 109 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at109p12l9batch0 : List Branch :=
  [⟨16, false, 32703, [], 0x0b55⟩,
   ⟨16, true, 32704, [], 0x0c55⟩,
   ⟨16, true, 32706, [], 0x0c53⟩,
   ⟨16, true, 32702, [], 0x0c55⟩,
   ⟨16, true, 32705, [], 0x0d55⟩,
   ⟨16, true, 32703, [], 0x0c54⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p12l9batch0Ok : proved 109 644 12 9 at109p12l9batch0 := by
  apply History.verify_sound (p := prefix12p9u109) prefix12p9u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at109p12l9a17r32703 : Cell 109 644 12 9 17 false 32703 :=
  at109p12l9batch0Ok.1

theorem at109p12l9m17r32704 : Cell 109 644 12 9 17 true 32704 :=
  at109p12l9batch0Ok.2.1

theorem at109p12l9m17r32706 : Cell 109 644 12 9 17 true 32706 :=
  at109p12l9batch0Ok.2.2.1

theorem at109p12l9m17r32702 : Cell 109 644 12 9 17 true 32702 :=
  at109p12l9batch0Ok.2.2.2.1

theorem at109p12l9m17r32705 : Cell 109 644 12 9 17 true 32705 :=
  at109p12l9batch0Ok.2.2.2.2.1

theorem at109p12l9m17r32703 : Cell 109 644 12 9 17 true 32703 :=
  at109p12l9batch0Ok.2.2.2.2.2.1

private def at109p26l10batch0 : List Branch :=
  [⟨16, true, 32702, [], 0x0a56⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p26l10batch0Ok : proved 109 644 26 10 at109p26l10batch0 := by
  apply History.verify_sound (p := prefix26p10u109) prefix26p10u109Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at109p26l10m17r32702 : Cell 109 644 26 10 17 true 32702 :=
  at109p26l10batch0Ok.1

private def at109p27l10batch0 : List Branch :=
  [⟨16, true, 32702, [], 0x0c52⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p27l10batch0Ok : proved 109 644 27 10 at109p27l10batch0 := by
  apply History.verify_sound (p := prefix27p10u109) prefix27p10u109Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at109p27l10m17r32702 : Cell 109 644 27 10 17 true 32702 :=
  at109p27l10batch0Ok.1

private def at109p13l9batch0 : List Branch :=
  [⟨16, false, 32703, [], 0x0b53⟩,
   ⟨16, true, 32704, [], 0x0c55⟩,
   ⟨16, true, 32706, [], 0x0c55⟩,
   ⟨16, true, 32705, [], 0x0c55⟩,
   ⟨16, true, 32703, [], 0x0c55⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p13l9batch0Ok : proved 109 644 13 9 at109p13l9batch0 := by
  apply History.verify_sound (p := prefix13p9u109) prefix13p9u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at109p13l9a17r32703 : Cell 109 644 13 9 17 false 32703 :=
  at109p13l9batch0Ok.1

theorem at109p13l9m17r32704 : Cell 109 644 13 9 17 true 32704 :=
  at109p13l9batch0Ok.2.1

theorem at109p13l9m17r32706 : Cell 109 644 13 9 17 true 32706 :=
  at109p13l9batch0Ok.2.2.1

theorem at109p13l9m17r32705 : Cell 109 644 13 9 17 true 32705 :=
  at109p13l9batch0Ok.2.2.2.1

theorem at109p13l9m17r32703 : Cell 109 644 13 9 17 true 32703 :=
  at109p13l9batch0Ok.2.2.2.2.1

theorem at109p13l9m17r32702 : Cell 109 644 13 9 17 true 32702 :=
  (Cell.halves (i := 13) (l := 9) at109p26l10m17r32702 at109p27l10m17r32702)

end CollatzLocal.Narrow.TwinClaim
end
