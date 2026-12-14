module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAN
public import Level.Count.Angles.PrefixBW
public import Level.Count.Angles.PrefixBY
public import Level.Count.Angles.PrefixAQ

/-! # The unmarked estimate at binary skip 109 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at109p10l9batch0 : List Branch :=
  [⟨16, false, 32704, [], 0x0c54⟩,
   ⟨16, false, 32702, [], 0x0b55⟩,
   ⟨16, false, 32705, [], 0x0c53⟩,
   ⟨16, false, 32703, [], 0x0c55⟩,
   ⟨16, true, 32704, [], 0x0d56⟩,
   ⟨16, true, 32706, [], 0x0d55⟩,
   ⟨16, true, 32702, [], 0x0d54⟩,
   ⟨16, true, 32705, [], 0x0e55⟩,
   ⟨16, true, 32701, [], 0x0c55⟩,
   ⟨16, true, 32703, [], 0x0d55⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p10l9batch0Ok : proved 109 644 10 9 at109p10l9batch0 := by
  apply History.verify_sound (p := prefix10p9u109) prefix10p9u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at109p10l9a17r32704 : Cell 109 644 10 9 17 false 32704 :=
  at109p10l9batch0Ok.1

theorem at109p10l9a17r32702 : Cell 109 644 10 9 17 false 32702 :=
  at109p10l9batch0Ok.2.1

theorem at109p10l9a17r32705 : Cell 109 644 10 9 17 false 32705 :=
  at109p10l9batch0Ok.2.2.1

theorem at109p10l9a17r32703 : Cell 109 644 10 9 17 false 32703 :=
  at109p10l9batch0Ok.2.2.2.1

theorem at109p10l9m17r32704 : Cell 109 644 10 9 17 true 32704 :=
  at109p10l9batch0Ok.2.2.2.2.1

theorem at109p10l9m17r32706 : Cell 109 644 10 9 17 true 32706 :=
  at109p10l9batch0Ok.2.2.2.2.2.1

theorem at109p10l9m17r32702 : Cell 109 644 10 9 17 true 32702 :=
  at109p10l9batch0Ok.2.2.2.2.2.2.1

theorem at109p10l9m17r32705 : Cell 109 644 10 9 17 true 32705 :=
  at109p10l9batch0Ok.2.2.2.2.2.2.2.1

theorem at109p10l9m17r32701 : Cell 109 644 10 9 17 true 32701 :=
  at109p10l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at109p10l9m17r32703 : Cell 109 644 10 9 17 true 32703 :=
  at109p10l9batch0Ok.2.2.2.2.2.2.2.2.2.1

private def at109p22l10batch0 : List Branch :=
  [⟨16, true, 32705, [], 0x0b56⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p22l10batch0Ok : proved 109 644 22 10 at109p22l10batch0 := by
  apply History.verify_sound (p := prefix22p10u109) prefix22p10u109Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at109p22l10m17r32705 : Cell 109 644 22 10 17 true 32705 :=
  at109p22l10batch0Ok.1

private def at109p23l10batch0 : List Branch :=
  [⟨16, true, 32705, [], 0x0d52⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p23l10batch0Ok : proved 109 644 23 10 at109p23l10batch0 := by
  apply History.verify_sound (p := prefix23p10u109) prefix23p10u109Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at109p23l10m17r32705 : Cell 109 644 23 10 17 true 32705 :=
  at109p23l10batch0Ok.1

private def at109p11l9batch0 : List Branch :=
  [⟨16, false, 32704, [], 0x0c55⟩,
   ⟨16, false, 32702, [], 0x0b54⟩,
   ⟨16, false, 32705, [], 0x0b55⟩,
   ⟨16, false, 32703, [], 0x0b56⟩,
   ⟨16, true, 32704, [], 0x0e54⟩,
   ⟨16, true, 32706, [], 0x0c55⟩,
   ⟨16, true, 32702, [], 0x0c55⟩,
   ⟨16, true, 32701, [], 0x0c54⟩,
   ⟨16, true, 32703, [], 0x0c56⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p11l9batch0Ok : proved 109 644 11 9 at109p11l9batch0 := by
  apply History.verify_sound (p := prefix11p9u109) prefix11p9u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at109p11l9a17r32704 : Cell 109 644 11 9 17 false 32704 :=
  at109p11l9batch0Ok.1

theorem at109p11l9a17r32702 : Cell 109 644 11 9 17 false 32702 :=
  at109p11l9batch0Ok.2.1

theorem at109p11l9a17r32705 : Cell 109 644 11 9 17 false 32705 :=
  at109p11l9batch0Ok.2.2.1

theorem at109p11l9a17r32703 : Cell 109 644 11 9 17 false 32703 :=
  at109p11l9batch0Ok.2.2.2.1

theorem at109p11l9m17r32704 : Cell 109 644 11 9 17 true 32704 :=
  at109p11l9batch0Ok.2.2.2.2.1

theorem at109p11l9m17r32706 : Cell 109 644 11 9 17 true 32706 :=
  at109p11l9batch0Ok.2.2.2.2.2.1

theorem at109p11l9m17r32702 : Cell 109 644 11 9 17 true 32702 :=
  at109p11l9batch0Ok.2.2.2.2.2.2.1

theorem at109p11l9m17r32701 : Cell 109 644 11 9 17 true 32701 :=
  at109p11l9batch0Ok.2.2.2.2.2.2.2.1

theorem at109p11l9m17r32703 : Cell 109 644 11 9 17 true 32703 :=
  at109p11l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at109p11l9m17r32705 : Cell 109 644 11 9 17 true 32705 :=
  (Cell.halves (i := 11) (l := 9) at109p22l10m17r32705 at109p23l10m17r32705)

end CollatzLocal.Narrow.TwinClaim
end
