module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBI
public import Level.Count.Angles.PrefixBK
public import Level.Count.Angles.PrefixU
public import Level.Count.Angles.PrefixZ

/-! # The unmarked estimate at binary skip 133 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at133p12l10batch0 : List Branch :=
  [⟨17, true, 65460, [], 0x0c66135d0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at133p12l10batch0Ok : proved 133 802 12 10 at133p12l10batch0 := by
  apply History.verify_sound (p := prefix12p10u133) prefix12p10u133Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at133p12l10m18r65460 : Cell 133 802 12 10 18 true 65460 :=
  at133p12l10batch0Ok.1

private def at133p13l10batch0 : List Branch :=
  [⟨17, true, 65460, [], 0x0c66⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at133p13l10batch0Ok : proved 133 802 13 10 at133p13l10batch0 := by
  apply History.verify_sound (p := prefix13p10u133) prefix13p10u133Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at133p13l10m18r65460 : Cell 133 802 13 10 18 true 65460 :=
  at133p13l10batch0Ok.1

private def at133p6l9batch0 : List Branch :=
  [⟨17, false, 65460, [], 0x0c65⟩,
   ⟨17, false, 65458, [], 0x0c65⟩,
   ⟨17, false, 65461, [], 0x0d62⟩,
   ⟨17, false, 65459, [], 0x0d63⟩,
   ⟨17, true, 65452, [], 0x0e60⟩,
   ⟨17, true, 65458, [], 0x0e64⟩,
   ⟨17, true, 65461, [], 0x0d65⟩,
   ⟨17, true, 65459, [], 0x0e65⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at133p6l9batch0Ok : proved 133 802 6 9 at133p6l9batch0 := by
  apply History.verify_sound (p := prefix6p9u133) prefix6p9u133Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at133p6l9a18r65460 : Cell 133 802 6 9 18 false 65460 :=
  at133p6l9batch0Ok.1

theorem at133p6l9a18r65458 : Cell 133 802 6 9 18 false 65458 :=
  at133p6l9batch0Ok.2.1

theorem at133p6l9a18r65461 : Cell 133 802 6 9 18 false 65461 :=
  at133p6l9batch0Ok.2.2.1

theorem at133p6l9a18r65459 : Cell 133 802 6 9 18 false 65459 :=
  at133p6l9batch0Ok.2.2.2.1

theorem at133p6l9m18r65452 : Cell 133 802 6 9 18 true 65452 :=
  at133p6l9batch0Ok.2.2.2.2.1

theorem at133p6l9m18r65458 : Cell 133 802 6 9 18 true 65458 :=
  at133p6l9batch0Ok.2.2.2.2.2.1

theorem at133p6l9m18r65461 : Cell 133 802 6 9 18 true 65461 :=
  at133p6l9batch0Ok.2.2.2.2.2.2.1

theorem at133p6l9m18r65459 : Cell 133 802 6 9 18 true 65459 :=
  at133p6l9batch0Ok.2.2.2.2.2.2.2.1

theorem at133p6l9m18r65460 : Cell 133 802 6 9 18 true 65460 :=
  (Cell.halves (i := 6) (l := 9) at133p12l10m18r65460 at133p13l10m18r65460)

private def at133p7l9batch0 : List Branch :=
  [⟨17, false, 65460, [], 0x0c64⟩,
   ⟨17, false, 65458, [], 0x0c63⟩,
   ⟨17, false, 65461, [], 0x0b65⟩,
   ⟨17, false, 65459, [], 0x0c65⟩,
   ⟨17, true, 65460, [], 0x0d65⟩,
   ⟨17, true, 65452, [], 0x0a65⟩,
   ⟨17, true, 65458, [], 0x0c65⟩,
   ⟨17, true, 65461, [], 0x0d64⟩,
   ⟨17, true, 65459, [], 0x0e64⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at133p7l9batch0Ok : proved 133 802 7 9 at133p7l9batch0 := by
  apply History.verify_sound (p := prefix7p9u133) prefix7p9u133Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at133p7l9a18r65460 : Cell 133 802 7 9 18 false 65460 :=
  at133p7l9batch0Ok.1

theorem at133p7l9a18r65458 : Cell 133 802 7 9 18 false 65458 :=
  at133p7l9batch0Ok.2.1

theorem at133p7l9a18r65461 : Cell 133 802 7 9 18 false 65461 :=
  at133p7l9batch0Ok.2.2.1

theorem at133p7l9a18r65459 : Cell 133 802 7 9 18 false 65459 :=
  at133p7l9batch0Ok.2.2.2.1

theorem at133p7l9m18r65460 : Cell 133 802 7 9 18 true 65460 :=
  at133p7l9batch0Ok.2.2.2.2.1

theorem at133p7l9m18r65452 : Cell 133 802 7 9 18 true 65452 :=
  at133p7l9batch0Ok.2.2.2.2.2.1

theorem at133p7l9m18r65458 : Cell 133 802 7 9 18 true 65458 :=
  at133p7l9batch0Ok.2.2.2.2.2.2.1

theorem at133p7l9m18r65461 : Cell 133 802 7 9 18 true 65461 :=
  at133p7l9batch0Ok.2.2.2.2.2.2.2.1

theorem at133p7l9m18r65459 : Cell 133 802 7 9 18 true 65459 :=
  at133p7l9batch0Ok.2.2.2.2.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
