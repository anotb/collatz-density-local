module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixY

/-! # The unmarked estimate at binary skip 133 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at133p7l8batch0 : List Branch :=
  [⟨17, false, 65460, [], 0x0b65⟩,
   ⟨17, false, 65461, [], 0x0b63⟩,
   ⟨17, false, 65459, [], 0x0c63⟩,
   ⟨17, true, 65460, [], 0x0d63⟩,
   ⟨17, true, 65458, [], 0x0c64⟩,
   ⟨17, true, 65462, [], 0x0b64⟩,
   ⟨17, true, 65461, [], 0x0c64⟩,
   ⟨17, true, 65459, [], 0x0c65⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at133p7l8batch0Ok : proved 133 802 7 8 at133p7l8batch0 := by
  apply History.verify_sound (p := prefix7p8u133) prefix7p8u133Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at133p7l8a18r65460 : Cell 133 802 7 8 18 false 65460 :=
  at133p7l8batch0Ok.1

theorem at133p7l8a18r65461 : Cell 133 802 7 8 18 false 65461 :=
  at133p7l8batch0Ok.2.1

theorem at133p7l8a18r65459 : Cell 133 802 7 8 18 false 65459 :=
  at133p7l8batch0Ok.2.2.1

theorem at133p7l8m18r65460 : Cell 133 802 7 8 18 true 65460 :=
  at133p7l8batch0Ok.2.2.2.1

theorem at133p7l8m18r65458 : Cell 133 802 7 8 18 true 65458 :=
  at133p7l8batch0Ok.2.2.2.2.1

theorem at133p7l8m18r65462 : Cell 133 802 7 8 18 true 65462 :=
  at133p7l8batch0Ok.2.2.2.2.2.1

theorem at133p7l8m18r65461 : Cell 133 802 7 8 18 true 65461 :=
  at133p7l8batch0Ok.2.2.2.2.2.2.1

theorem at133p7l8m18r65459 : Cell 133 802 7 8 18 true 65459 :=
  at133p7l8batch0Ok.2.2.2.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
