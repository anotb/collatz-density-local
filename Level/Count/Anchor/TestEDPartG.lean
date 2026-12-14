module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixL
public import Level.Count.Angles.PrefixQ

/-! # The unmarked estimate at binary skip 133 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at133p4l10batch0 : List Branch :=
  [⟨17, false, 65456, [], 0x0c66⟩,
   ⟨17, false, 65460, [], 0x0c68165e0000155e0000145e0000135e0000⟩,
   ⟨17, false, 65458, [], 0x0f64⟩,
   ⟨17, false, 65457, [], 0x0c66⟩,
   ⟨17, false, 65459, [], 0x0d66⟩,
   ⟨17, true, 65456, [], 0x0c66⟩,
   ⟨17, true, 65460, [], 0x0e65⟩,
   ⟨17, true, 65458, [], 0x0e66⟩,
   ⟨17, true, 65457, [], 0x0e65⟩,
   ⟨17, true, 65461, [], 0x0d65⟩,
   ⟨17, true, 65459, [], 0x0e66135e0000⟩,
   ⟨17, true, 65451, [], 0x0e61⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at133p4l10batch0Ok : proved 133 802 4 10 at133p4l10batch0 := by
  apply History.verify_sound (p := prefix4p10u133) prefix4p10u133Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at133p4l10a18r65456 : Cell 133 802 4 10 18 false 65456 :=
  at133p4l10batch0Ok.1

theorem at133p4l10a18r65460 : Cell 133 802 4 10 18 false 65460 :=
  at133p4l10batch0Ok.2.1

theorem at133p4l10a18r65458 : Cell 133 802 4 10 18 false 65458 :=
  at133p4l10batch0Ok.2.2.1

theorem at133p4l10a18r65457 : Cell 133 802 4 10 18 false 65457 :=
  at133p4l10batch0Ok.2.2.2.1

theorem at133p4l10a18r65459 : Cell 133 802 4 10 18 false 65459 :=
  at133p4l10batch0Ok.2.2.2.2.1

theorem at133p4l10m18r65456 : Cell 133 802 4 10 18 true 65456 :=
  at133p4l10batch0Ok.2.2.2.2.2.1

theorem at133p4l10m18r65460 : Cell 133 802 4 10 18 true 65460 :=
  at133p4l10batch0Ok.2.2.2.2.2.2.1

theorem at133p4l10m18r65458 : Cell 133 802 4 10 18 true 65458 :=
  at133p4l10batch0Ok.2.2.2.2.2.2.2.1

theorem at133p4l10m18r65457 : Cell 133 802 4 10 18 true 65457 :=
  at133p4l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at133p4l10m18r65461 : Cell 133 802 4 10 18 true 65461 :=
  at133p4l10batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at133p4l10m18r65459 : Cell 133 802 4 10 18 true 65459 :=
  at133p4l10batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at133p4l10m18r65451 : Cell 133 802 4 10 18 true 65451 :=
  at133p4l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

private def at133p5l10batch0 : List Branch :=
  [⟨17, false, 65456, [], 0x0b67146200000b670000⟩,
   ⟨17, false, 65460, [], 0x0c66⟩,
   ⟨17, false, 65458, [], 0x0c66⟩,
   ⟨17, false, 65457, [], 0x0d64⟩,
   ⟨17, false, 65459, [], 0x0d65⟩,
   ⟨17, true, 65456, [], 0x0d64⟩,
   ⟨17, true, 65460, [], 0x0d66⟩,
   ⟨17, true, 65458, [], 0x0e65⟩,
   ⟨17, true, 65457, [], 0x0d66⟩,
   ⟨17, true, 65461, [], 0x0c66⟩,
   ⟨17, true, 65459, [], 0x0e66⟩,
   ⟨17, true, 65451, [], 0x0b66⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at133p5l10batch0Ok : proved 133 802 5 10 at133p5l10batch0 := by
  apply History.verify_sound (p := prefix5p10u133) prefix5p10u133Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at133p5l10a18r65456 : Cell 133 802 5 10 18 false 65456 :=
  at133p5l10batch0Ok.1

theorem at133p5l10a18r65460 : Cell 133 802 5 10 18 false 65460 :=
  at133p5l10batch0Ok.2.1

theorem at133p5l10a18r65458 : Cell 133 802 5 10 18 false 65458 :=
  at133p5l10batch0Ok.2.2.1

theorem at133p5l10a18r65457 : Cell 133 802 5 10 18 false 65457 :=
  at133p5l10batch0Ok.2.2.2.1

theorem at133p5l10a18r65459 : Cell 133 802 5 10 18 false 65459 :=
  at133p5l10batch0Ok.2.2.2.2.1

theorem at133p5l10m18r65456 : Cell 133 802 5 10 18 true 65456 :=
  at133p5l10batch0Ok.2.2.2.2.2.1

theorem at133p5l10m18r65460 : Cell 133 802 5 10 18 true 65460 :=
  at133p5l10batch0Ok.2.2.2.2.2.2.1

theorem at133p5l10m18r65458 : Cell 133 802 5 10 18 true 65458 :=
  at133p5l10batch0Ok.2.2.2.2.2.2.2.1

theorem at133p5l10m18r65457 : Cell 133 802 5 10 18 true 65457 :=
  at133p5l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at133p5l10m18r65461 : Cell 133 802 5 10 18 true 65461 :=
  at133p5l10batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at133p5l10m18r65459 : Cell 133 802 5 10 18 true 65459 :=
  at133p5l10batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at133p5l10m18r65451 : Cell 133 802 5 10 18 true 65451 :=
  at133p5l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
