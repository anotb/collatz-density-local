module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBC
public import Level.Count.Angles.PrefixBD
public import Level.Count.Angles.PrefixBG
public import Level.Count.Angles.PrefixAR

/-! # The unmarked estimate at binary skip 109 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at109p20l11batch0 : List Branch :=
  [⟨16, true, 32704, [], 0x0d55⟩,
   ⟨16, true, 32700, [], 0x0c53⟩,
   ⟨16, true, 32699, [], 0x0a57⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p20l11batch0Ok : proved 109 644 20 11 at109p20l11batch0 := by
  apply History.verify_sound (p := prefix20p11u109) prefix20p11u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at109p20l11m17r32704 : Cell 109 644 20 11 17 true 32704 :=
  at109p20l11batch0Ok.1

theorem at109p20l11m17r32700 : Cell 109 644 20 11 17 true 32700 :=
  at109p20l11batch0Ok.2.1

theorem at109p20l11m17r32699 : Cell 109 644 20 11 17 true 32699 :=
  at109p20l11batch0Ok.2.2.1

private def at109p42l12batch0 : List Branch :=
  [⟨16, true, 32699, [], 0x0959145100000958000009580000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p42l12batch0Ok : proved 109 644 42 12 at109p42l12batch0 := by
  apply History.verify_sound (p := (warm 42 12 109)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at109p42l12m17r32699 : Cell 109 644 42 12 17 true 32699 :=
  at109p42l12batch0Ok.1

private def at109p43l12batch0 : List Branch :=
  [⟨16, true, 32699, [], 0x0a57⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p43l12batch0Ok : proved 109 644 43 12 at109p43l12batch0 := by
  apply History.verify_sound (p := (warm 43 12 109)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at109p43l12m17r32699 : Cell 109 644 43 12 17 true 32699 :=
  at109p43l12batch0Ok.1

private def at109p21l11batch0 : List Branch :=
  [⟨16, true, 32704, [], 0x0c56⟩,
   ⟨16, true, 32700, [], 0x0a57⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p21l11batch0Ok : proved 109 644 21 11 at109p21l11batch0 := by
  apply History.verify_sound (p := prefix21p11u109) prefix21p11u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at109p21l11m17r32704 : Cell 109 644 21 11 17 true 32704 :=
  at109p21l11batch0Ok.1

theorem at109p21l11m17r32700 : Cell 109 644 21 11 17 true 32700 :=
  at109p21l11batch0Ok.2.1

theorem at109p21l11m17r32699 : Cell 109 644 21 11 17 true 32699 :=
  (Cell.halves (i := 21) (l := 11) at109p42l12m17r32699 at109p43l12m17r32699)

private def at109p10l10batch0 : List Branch :=
  [⟨16, false, 32704, [], 0x0c56⟩,
   ⟨16, false, 32700, [], 0x0a56⟩,
   ⟨16, false, 32702, [], 0x0c56⟩,
   ⟨16, false, 32705, [], 0x0c55⟩,
   ⟨16, false, 32703, [], 0x0c56⟩,
   ⟨16, true, 32706, [], 0x0d54⟩,
   ⟨16, true, 32702, [], 0x0e55⟩,
   ⟨16, true, 32705, [], 0x0e55⟩,
   ⟨16, true, 32701, [], 0x0c56⟩,
   ⟨16, true, 32707, [], 0x0d51⟩,
   ⟨16, true, 32703, [], 0x0d56⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p10l10batch0Ok : proved 109 644 10 10 at109p10l10batch0 := by
  apply History.verify_sound (p := prefix10p10u109) prefix10p10u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at109p10l10a17r32704 : Cell 109 644 10 10 17 false 32704 :=
  at109p10l10batch0Ok.1

theorem at109p10l10a17r32700 : Cell 109 644 10 10 17 false 32700 :=
  at109p10l10batch0Ok.2.1

theorem at109p10l10a17r32702 : Cell 109 644 10 10 17 false 32702 :=
  at109p10l10batch0Ok.2.2.1

theorem at109p10l10a17r32705 : Cell 109 644 10 10 17 false 32705 :=
  at109p10l10batch0Ok.2.2.2.1

theorem at109p10l10a17r32703 : Cell 109 644 10 10 17 false 32703 :=
  at109p10l10batch0Ok.2.2.2.2.1

theorem at109p10l10m17r32706 : Cell 109 644 10 10 17 true 32706 :=
  at109p10l10batch0Ok.2.2.2.2.2.1

theorem at109p10l10m17r32702 : Cell 109 644 10 10 17 true 32702 :=
  at109p10l10batch0Ok.2.2.2.2.2.2.1

theorem at109p10l10m17r32705 : Cell 109 644 10 10 17 true 32705 :=
  at109p10l10batch0Ok.2.2.2.2.2.2.2.1

theorem at109p10l10m17r32701 : Cell 109 644 10 10 17 true 32701 :=
  at109p10l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at109p10l10m17r32707 : Cell 109 644 10 10 17 true 32707 :=
  at109p10l10batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at109p10l10m17r32703 : Cell 109 644 10 10 17 true 32703 :=
  at109p10l10batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at109p10l10m17r32704 : Cell 109 644 10 10 17 true 32704 :=
  (Cell.halves (i := 10) (l := 10) at109p20l11m17r32704 at109p21l11m17r32704)

theorem at109p10l10m17r32700 : Cell 109 644 10 10 17 true 32700 :=
  (Cell.halves (i := 10) (l := 10) at109p20l11m17r32700 at109p21l11m17r32700)

theorem at109p10l10m17r32699 : Cell 109 644 10 10 17 true 32699 :=
  (Cell.halves (i := 10) (l := 10) at109p20l11m17r32699 at109p21l11m17r32699)

private def at109p11l10batch0 : List Branch :=
  [⟨16, false, 32704, [], 0x0c55⟩,
   ⟨16, false, 32700, [], 0x0c53⟩,
   ⟨16, false, 32702, [], 0x0c55⟩,
   ⟨16, false, 32705, [], 0x0c56⟩,
   ⟨16, false, 32703, [], 0x0c54⟩,
   ⟨16, true, 32704, [], 0x0e56⟩,
   ⟨16, true, 32700, [], 0x0b56⟩,
   ⟨16, true, 32706, [], 0x0c56⟩,
   ⟨16, true, 32702, [], 0x0c56⟩,
   ⟨16, true, 32705, [], 0x0d56⟩,
   ⟨16, true, 32701, [], 0x0c55⟩,
   ⟨16, true, 32707, [], 0x0b56⟩,
   ⟨16, true, 32699, [], 0x0a56⟩,
   ⟨16, true, 32703, [], 0x0d56⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p11l10batch0Ok : proved 109 644 11 10 at109p11l10batch0 := by
  apply History.verify_sound (p := prefix11p10u109) prefix11p10u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at109p11l10a17r32704 : Cell 109 644 11 10 17 false 32704 :=
  at109p11l10batch0Ok.1

theorem at109p11l10a17r32700 : Cell 109 644 11 10 17 false 32700 :=
  at109p11l10batch0Ok.2.1

theorem at109p11l10a17r32702 : Cell 109 644 11 10 17 false 32702 :=
  at109p11l10batch0Ok.2.2.1

theorem at109p11l10a17r32705 : Cell 109 644 11 10 17 false 32705 :=
  at109p11l10batch0Ok.2.2.2.1

theorem at109p11l10a17r32703 : Cell 109 644 11 10 17 false 32703 :=
  at109p11l10batch0Ok.2.2.2.2.1

theorem at109p11l10m17r32704 : Cell 109 644 11 10 17 true 32704 :=
  at109p11l10batch0Ok.2.2.2.2.2.1

theorem at109p11l10m17r32700 : Cell 109 644 11 10 17 true 32700 :=
  at109p11l10batch0Ok.2.2.2.2.2.2.1

theorem at109p11l10m17r32706 : Cell 109 644 11 10 17 true 32706 :=
  at109p11l10batch0Ok.2.2.2.2.2.2.2.1

theorem at109p11l10m17r32702 : Cell 109 644 11 10 17 true 32702 :=
  at109p11l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at109p11l10m17r32705 : Cell 109 644 11 10 17 true 32705 :=
  at109p11l10batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at109p11l10m17r32701 : Cell 109 644 11 10 17 true 32701 :=
  at109p11l10batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at109p11l10m17r32707 : Cell 109 644 11 10 17 true 32707 :=
  at109p11l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p11l10m17r32699 : Cell 109 644 11 10 17 true 32699 :=
  at109p11l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p11l10m17r32703 : Cell 109 644 11 10 17 true 32703 :=
  at109p11l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
