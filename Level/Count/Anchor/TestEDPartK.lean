module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAF
public import Level.Count.Angles.PrefixAJ
public import Level.Count.Angles.PrefixK
public import Level.Count.Angles.PrefixP

/-! # The unmarked estimate at binary skip 133 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at133p8l10batch0 : List Branch :=
  [⟨17, true, 65458, [], 0x0d65⟩,
   ⟨17, true, 65459, [], 0x0d66⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at133p8l10batch0Ok : proved 133 802 8 10 at133p8l10batch0 := by
  apply History.verify_sound (p := prefix8p10u133) prefix8p10u133Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at133p8l10m18r65458 : Cell 133 802 8 10 18 true 65458 :=
  at133p8l10batch0Ok.1

theorem at133p8l10m18r65459 : Cell 133 802 8 10 18 true 65459 :=
  at133p8l10batch0Ok.2.1

private def at133p9l10batch0 : List Branch :=
  [⟨17, true, 65458, [], 0x0c66⟩,
   ⟨17, true, 65459, [], 0x0e64⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at133p9l10batch0Ok : proved 133 802 9 10 at133p9l10batch0 := by
  apply History.verify_sound (p := prefix9p10u133) prefix9p10u133Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at133p9l10m18r65458 : Cell 133 802 9 10 18 true 65458 :=
  at133p9l10batch0Ok.1

theorem at133p9l10m18r65459 : Cell 133 802 9 10 18 true 65459 :=
  at133p9l10batch0Ok.2.1

private def at133p4l9batch0 : List Branch :=
  [⟨17, false, 65456, [], 0x0c65⟩,
   ⟨17, false, 65460, [], 0x0d65⟩,
   ⟨17, false, 65458, [], 0x0e64⟩,
   ⟨17, false, 65457, [], 0x0c65⟩,
   ⟨17, false, 65461, [], 0x0d64⟩,
   ⟨17, false, 65459, [], 0x0d65⟩,
   ⟨17, true, 65456, [], 0x0d65⟩,
   ⟨14, true, 6768, [], 0x0d5d⟩,
   ⟨13, true, 2104, [], 0x0d5d⟩,
   ⟨17, true, 65460, [], 0x0f65⟩,
   ⟨17, true, 65462, [], 0x0e62⟩,
   ⟨17, true, 65454, [], 0x0c65⟩,
   ⟨17, true, 65457, [], 0x0e65⟩,
   ⟨17, true, 65461, [], 0x0e64⟩,
   ⟨17, true, 65455, [], 0x0c64⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at133p4l9batch0Ok : proved 133 802 4 9 at133p4l9batch0 := by
  apply History.verify_sound (p := prefix4p9u133) prefix4p9u133Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at133p4l9a18r65456 : Cell 133 802 4 9 18 false 65456 :=
  at133p4l9batch0Ok.1

theorem at133p4l9a18r65460 : Cell 133 802 4 9 18 false 65460 :=
  at133p4l9batch0Ok.2.1

theorem at133p4l9a18r65458 : Cell 133 802 4 9 18 false 65458 :=
  at133p4l9batch0Ok.2.2.1

theorem at133p4l9a18r65457 : Cell 133 802 4 9 18 false 65457 :=
  at133p4l9batch0Ok.2.2.2.1

theorem at133p4l9a18r65461 : Cell 133 802 4 9 18 false 65461 :=
  at133p4l9batch0Ok.2.2.2.2.1

theorem at133p4l9a18r65459 : Cell 133 802 4 9 18 false 65459 :=
  at133p4l9batch0Ok.2.2.2.2.2.1

theorem at133p4l9m18r65456 : Cell 133 802 4 9 18 true 65456 :=
  at133p4l9batch0Ok.2.2.2.2.2.2.1

theorem at133p4l9m15r6768 : Cell 133 802 4 9 15 true 6768 :=
  at133p4l9batch0Ok.2.2.2.2.2.2.2.1

theorem at133p4l9m14r2104 : Cell 133 802 4 9 14 true 2104 :=
  at133p4l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at133p4l9m18r65460 : Cell 133 802 4 9 18 true 65460 :=
  at133p4l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at133p4l9m18r65462 : Cell 133 802 4 9 18 true 65462 :=
  at133p4l9batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at133p4l9m18r65454 : Cell 133 802 4 9 18 true 65454 :=
  at133p4l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at133p4l9m18r65457 : Cell 133 802 4 9 18 true 65457 :=
  at133p4l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at133p4l9m18r65461 : Cell 133 802 4 9 18 true 65461 :=
  at133p4l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at133p4l9m18r65455 : Cell 133 802 4 9 18 true 65455 :=
  at133p4l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at133p4l9m18r65458 : Cell 133 802 4 9 18 true 65458 :=
  (Cell.halves (i := 4) (l := 9) at133p8l10m18r65458 at133p9l10m18r65458)

theorem at133p4l9m18r65459 : Cell 133 802 4 9 18 true 65459 :=
  (Cell.halves (i := 4) (l := 9) at133p8l10m18r65459 at133p9l10m18r65459)

private def at133p5l9batch0 : List Branch :=
  [⟨17, false, 65456, [], 0x0c64⟩,
   ⟨17, false, 65460, [], 0x0d64⟩,
   ⟨17, false, 65458, [], 0x0c65⟩,
   ⟨17, false, 65457, [], 0x0c64⟩,
   ⟨17, false, 65461, [], 0x0c65⟩,
   ⟨17, false, 65459, [], 0x0c65⟩,
   ⟨17, true, 65456, [], 0x0e63⟩,
   ⟨14, true, 6768, [], 0x0d5d⟩,
   ⟨13, true, 2104, [], 0x0d5d⟩,
   ⟨17, true, 65460, [], 0x0e65⟩,
   ⟨17, true, 65458, [], 0x0e65⟩,
   ⟨17, true, 65462, [], 0x0c65⟩,
   ⟨17, true, 65454, [], 0x0d62⟩,
   ⟨17, true, 65457, [], 0x0e64⟩,
   ⟨17, true, 65461, [], 0x0d65⟩,
   ⟨17, true, 65459, [], 0x0e65⟩,
   ⟨17, true, 65455, [], 0x0c65⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at133p5l9batch0Ok : proved 133 802 5 9 at133p5l9batch0 := by
  apply History.verify_sound (p := prefix5p9u133) prefix5p9u133Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at133p5l9a18r65456 : Cell 133 802 5 9 18 false 65456 :=
  at133p5l9batch0Ok.1

theorem at133p5l9a18r65460 : Cell 133 802 5 9 18 false 65460 :=
  at133p5l9batch0Ok.2.1

theorem at133p5l9a18r65458 : Cell 133 802 5 9 18 false 65458 :=
  at133p5l9batch0Ok.2.2.1

theorem at133p5l9a18r65457 : Cell 133 802 5 9 18 false 65457 :=
  at133p5l9batch0Ok.2.2.2.1

theorem at133p5l9a18r65461 : Cell 133 802 5 9 18 false 65461 :=
  at133p5l9batch0Ok.2.2.2.2.1

theorem at133p5l9a18r65459 : Cell 133 802 5 9 18 false 65459 :=
  at133p5l9batch0Ok.2.2.2.2.2.1

theorem at133p5l9m18r65456 : Cell 133 802 5 9 18 true 65456 :=
  at133p5l9batch0Ok.2.2.2.2.2.2.1

theorem at133p5l9m15r6768 : Cell 133 802 5 9 15 true 6768 :=
  at133p5l9batch0Ok.2.2.2.2.2.2.2.1

theorem at133p5l9m14r2104 : Cell 133 802 5 9 14 true 2104 :=
  at133p5l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at133p5l9m18r65460 : Cell 133 802 5 9 18 true 65460 :=
  at133p5l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at133p5l9m18r65458 : Cell 133 802 5 9 18 true 65458 :=
  at133p5l9batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at133p5l9m18r65462 : Cell 133 802 5 9 18 true 65462 :=
  at133p5l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at133p5l9m18r65454 : Cell 133 802 5 9 18 true 65454 :=
  at133p5l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at133p5l9m18r65457 : Cell 133 802 5 9 18 true 65457 :=
  at133p5l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at133p5l9m18r65461 : Cell 133 802 5 9 18 true 65461 :=
  at133p5l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at133p5l9m18r65459 : Cell 133 802 5 9 18 true 65459 :=
  at133p5l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at133p5l9m18r65455 : Cell 133 802 5 9 18 true 65455 :=
  at133p5l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
