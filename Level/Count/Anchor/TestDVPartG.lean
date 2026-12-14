module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixL
public import Level.Count.Angles.PrefixQ

/-! # The unmarked estimate at binary skip 125 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at125p4l10batch0 : List Branch :=
  [⟨17, false, 65464, [], 0x0c61⟩,
   ⟨17, false, 65462, [], 0x0d5f⟩,
   ⟨17, false, 65465, [], 0x0d5e⟩,
   ⟨17, false, 65461, [], 0x0c61⟩,
   ⟨17, false, 65459, [], 0x0b60⟩,
   ⟨17, false, 65463, [], 0x0d5f⟩,
   ⟨17, true, 65464, [], 0x0d61⟩,
   ⟨17, true, 65462, [], 0x0e60⟩,
   ⟨17, true, 65465, [], 0x0d60⟩,
   ⟨17, true, 65461, [], 0x0c61⟩,
   ⟨17, true, 65463, [], 0x0e60⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at125p4l10batch0Ok : proved 125 794 4 10 at125p4l10batch0 := by
  apply History.verify_sound (p := prefix4p10u125) prefix4p10u125Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at125p4l10a18r65464 : Cell 125 794 4 10 18 false 65464 :=
  at125p4l10batch0Ok.1

theorem at125p4l10a18r65462 : Cell 125 794 4 10 18 false 65462 :=
  at125p4l10batch0Ok.2.1

theorem at125p4l10a18r65465 : Cell 125 794 4 10 18 false 65465 :=
  at125p4l10batch0Ok.2.2.1

theorem at125p4l10a18r65461 : Cell 125 794 4 10 18 false 65461 :=
  at125p4l10batch0Ok.2.2.2.1

theorem at125p4l10a18r65459 : Cell 125 794 4 10 18 false 65459 :=
  at125p4l10batch0Ok.2.2.2.2.1

theorem at125p4l10a18r65463 : Cell 125 794 4 10 18 false 65463 :=
  at125p4l10batch0Ok.2.2.2.2.2.1

theorem at125p4l10m18r65464 : Cell 125 794 4 10 18 true 65464 :=
  at125p4l10batch0Ok.2.2.2.2.2.2.1

theorem at125p4l10m18r65462 : Cell 125 794 4 10 18 true 65462 :=
  at125p4l10batch0Ok.2.2.2.2.2.2.2.1

theorem at125p4l10m18r65465 : Cell 125 794 4 10 18 true 65465 :=
  at125p4l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at125p4l10m18r65461 : Cell 125 794 4 10 18 true 65461 :=
  at125p4l10batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at125p4l10m18r65463 : Cell 125 794 4 10 18 true 65463 :=
  at125p4l10batch0Ok.2.2.2.2.2.2.2.2.2.2.1

private def at125p5l10batch0 : List Branch :=
  [⟨17, false, 65464, [], 0x0c60⟩,
   ⟨17, false, 65462, [], 0x0c61⟩,
   ⟨17, false, 65465, [], 0x0b61⟩,
   ⟨17, false, 65461, [], 0x0b62145d00000b610000⟩,
   ⟨17, false, 65459, [], 0x0c5e⟩,
   ⟨17, false, 65463, [], 0x0c60⟩,
   ⟨17, true, 65464, [], 0x0d60⟩,
   ⟨17, true, 65462, [], 0x0e5f⟩,
   ⟨17, true, 65465, [], 0x0c61⟩,
   ⟨17, true, 65461, [], 0x0d5f⟩,
   ⟨17, true, 65463, [], 0x0c61⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at125p5l10batch0Ok : proved 125 794 5 10 at125p5l10batch0 := by
  apply History.verify_sound (p := prefix5p10u125) prefix5p10u125Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at125p5l10a18r65464 : Cell 125 794 5 10 18 false 65464 :=
  at125p5l10batch0Ok.1

theorem at125p5l10a18r65462 : Cell 125 794 5 10 18 false 65462 :=
  at125p5l10batch0Ok.2.1

theorem at125p5l10a18r65465 : Cell 125 794 5 10 18 false 65465 :=
  at125p5l10batch0Ok.2.2.1

theorem at125p5l10a18r65461 : Cell 125 794 5 10 18 false 65461 :=
  at125p5l10batch0Ok.2.2.2.1

theorem at125p5l10a18r65459 : Cell 125 794 5 10 18 false 65459 :=
  at125p5l10batch0Ok.2.2.2.2.1

theorem at125p5l10a18r65463 : Cell 125 794 5 10 18 false 65463 :=
  at125p5l10batch0Ok.2.2.2.2.2.1

theorem at125p5l10m18r65464 : Cell 125 794 5 10 18 true 65464 :=
  at125p5l10batch0Ok.2.2.2.2.2.2.1

theorem at125p5l10m18r65462 : Cell 125 794 5 10 18 true 65462 :=
  at125p5l10batch0Ok.2.2.2.2.2.2.2.1

theorem at125p5l10m18r65465 : Cell 125 794 5 10 18 true 65465 :=
  at125p5l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at125p5l10m18r65461 : Cell 125 794 5 10 18 true 65461 :=
  at125p5l10batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at125p5l10m18r65463 : Cell 125 794 5 10 18 true 65463 :=
  at125p5l10batch0Ok.2.2.2.2.2.2.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
