module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAX
public import Level.Count.Angles.PrefixBC
public import Level.Count.Angles.PrefixAF
public import Level.Count.Angles.PrefixAJ

/-! # The unmarked estimate at binary skip 101 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at101p16l11batch0 : List Branch :=
  [⟨16, true, 32706, [], 0x0a52⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at101p16l11batch0Ok : proved 101 644 16 11 at101p16l11batch0 := by
  apply History.verify_sound (p := prefix16p11u101) prefix16p11u101Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at101p16l11m17r32706 : Cell 101 644 16 11 17 true 32706 :=
  at101p16l11batch0Ok.1

private def at101p17l11batch0 : List Branch :=
  [⟨16, true, 32706, [], 0x0b4e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at101p17l11batch0Ok : proved 101 644 17 11 at101p17l11batch0 := by
  apply History.verify_sound (p := prefix17p11u101) prefix17p11u101Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at101p17l11m17r32706 : Cell 101 644 17 11 17 true 32706 :=
  at101p17l11batch0Ok.1

private def at101p8l10batch0 : List Branch :=
  [⟨16, true, 32708, [], 0x0b51⟩,
   ⟨16, true, 32705, [], 0x0a51⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at101p8l10batch0Ok : proved 101 644 8 10 at101p8l10batch0 := by
  apply History.verify_sound (p := prefix8p10u101) prefix8p10u101Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at101p8l10m17r32708 : Cell 101 644 8 10 17 true 32708 :=
  at101p8l10batch0Ok.1

theorem at101p8l10m17r32705 : Cell 101 644 8 10 17 true 32705 :=
  at101p8l10batch0Ok.2.1

theorem at101p8l10m17r32706 : Cell 101 644 8 10 17 true 32706 :=
  (Cell.halves (i := 8) (l := 10) at101p16l11m17r32706 at101p17l11m17r32706)

private def at101p9l10batch0 : List Branch :=
  [⟨16, true, 32708, [], 0x0b4f⟩,
   ⟨16, true, 32706, [], 0x0a51⟩,
   ⟨16, true, 32705, [], 0x0b4e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at101p9l10batch0Ok : proved 101 644 9 10 at101p9l10batch0 := by
  apply History.verify_sound (p := prefix9p10u101) prefix9p10u101Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at101p9l10m17r32708 : Cell 101 644 9 10 17 true 32708 :=
  at101p9l10batch0Ok.1

theorem at101p9l10m17r32706 : Cell 101 644 9 10 17 true 32706 :=
  at101p9l10batch0Ok.2.1

theorem at101p9l10m17r32705 : Cell 101 644 9 10 17 true 32705 :=
  at101p9l10batch0Ok.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
