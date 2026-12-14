module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixM
public import Level.Count.Angles.PrefixN

/-! # The unmarked estimate at binary skip 101 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at101p4l11batch0 : List Branch :=
  [⟨16, false, 32708, [], 0x0b50⟩,
   ⟨16, false, 32706, [], 0x0b51⟩,
   ⟨16, true, 32708, [], 0x0c4f⟩,
   ⟨16, true, 32706, [], 0x0b52⟩,
   ⟨16, true, 32705, [], 0x0b51⟩,
   ⟨16, true, 32709, [], 0x0b52⟩,
   ⟨16, true, 32707, [], 0x0c51⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at101p4l11batch0Ok : proved 101 644 4 11 at101p4l11batch0 := by
  apply History.verify_sound (p := prefix4p11u101) prefix4p11u101Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at101p4l11a17r32708 : Cell 101 644 4 11 17 false 32708 :=
  at101p4l11batch0Ok.1

theorem at101p4l11a17r32706 : Cell 101 644 4 11 17 false 32706 :=
  at101p4l11batch0Ok.2.1

theorem at101p4l11m17r32708 : Cell 101 644 4 11 17 true 32708 :=
  at101p4l11batch0Ok.2.2.1

theorem at101p4l11m17r32706 : Cell 101 644 4 11 17 true 32706 :=
  at101p4l11batch0Ok.2.2.2.1

theorem at101p4l11m17r32705 : Cell 101 644 4 11 17 true 32705 :=
  at101p4l11batch0Ok.2.2.2.2.1

theorem at101p4l11m17r32709 : Cell 101 644 4 11 17 true 32709 :=
  at101p4l11batch0Ok.2.2.2.2.2.1

theorem at101p4l11m17r32707 : Cell 101 644 4 11 17 true 32707 :=
  at101p4l11batch0Ok.2.2.2.2.2.2.1

private def at101p5l11batch0 : List Branch :=
  [⟨16, false, 32708, [], 0x0b51⟩,
   ⟨16, false, 32706, [], 0x0b50⟩,
   ⟨16, true, 32708, [], 0x0b52⟩,
   ⟨16, true, 32706, [], 0x0b51⟩,
   ⟨16, true, 32705, [], 0x0c4f⟩,
   ⟨16, true, 32709, [], 0x0b50⟩,
   ⟨16, true, 32707, [], 0x0b52⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at101p5l11batch0Ok : proved 101 644 5 11 at101p5l11batch0 := by
  apply History.verify_sound (p := prefix5p11u101) prefix5p11u101Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at101p5l11a17r32708 : Cell 101 644 5 11 17 false 32708 :=
  at101p5l11batch0Ok.1

theorem at101p5l11a17r32706 : Cell 101 644 5 11 17 false 32706 :=
  at101p5l11batch0Ok.2.1

theorem at101p5l11m17r32708 : Cell 101 644 5 11 17 true 32708 :=
  at101p5l11batch0Ok.2.2.1

theorem at101p5l11m17r32706 : Cell 101 644 5 11 17 true 32706 :=
  at101p5l11batch0Ok.2.2.2.1

theorem at101p5l11m17r32705 : Cell 101 644 5 11 17 true 32705 :=
  at101p5l11batch0Ok.2.2.2.2.1

theorem at101p5l11m17r32709 : Cell 101 644 5 11 17 true 32709 :=
  at101p5l11batch0Ok.2.2.2.2.2.1

theorem at101p5l11m17r32707 : Cell 101 644 5 11 17 true 32707 :=
  at101p5l11batch0Ok.2.2.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
