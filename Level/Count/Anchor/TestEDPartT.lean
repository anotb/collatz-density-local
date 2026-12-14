module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAD
public import Level.Count.Angles.PrefixCY
public import Level.Count.Angles.PrefixCZ
public import Level.Count.Angles.PrefixAH

/-! # The unmarked estimate at binary skip 133 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at133p8l8batch0 : List Branch :=
  [⟨17, true, 65457, [], 0x0c62⟩,
   ⟨17, true, 65461, [], 0x0b65⟩,
   ⟨17, true, 65453, [], 0x0a65⟩,
   ⟨17, true, 65459, [], 0x0c64⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at133p8l8batch0Ok : proved 133 802 8 8 at133p8l8batch0 := by
  apply History.verify_sound (p := prefix8p8u133) prefix8p8u133Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at133p8l8m18r65457 : Cell 133 802 8 8 18 true 65457 :=
  at133p8l8batch0Ok.1

theorem at133p8l8m18r65461 : Cell 133 802 8 8 18 true 65461 :=
  at133p8l8batch0Ok.2.1

theorem at133p8l8m18r65453 : Cell 133 802 8 8 18 true 65453 :=
  at133p8l8batch0Ok.2.2.1

theorem at133p8l8m18r65459 : Cell 133 802 8 8 18 true 65459 :=
  at133p8l8batch0Ok.2.2.2.1

private def at133p18l9batch0 : List Branch :=
  [⟨17, true, 65461, [], 0x0e5f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at133p18l9batch0Ok : proved 133 802 18 9 at133p18l9batch0 := by
  apply History.verify_sound (p := prefix18p9u133) prefix18p9u133Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at133p18l9m18r65461 : Cell 133 802 18 9 18 true 65461 :=
  at133p18l9batch0Ok.1

private def at133p19l9batch0 : List Branch :=
  [⟨17, true, 65461, [], 0x0a65⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at133p19l9batch0Ok : proved 133 802 19 9 at133p19l9batch0 := by
  apply History.verify_sound (p := prefix19p9u133) prefix19p9u133Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at133p19l9m18r65461 : Cell 133 802 19 9 18 true 65461 :=
  at133p19l9batch0Ok.1

private def at133p9l8batch0 : List Branch :=
  [⟨17, true, 65457, [], 0x0a65⟩,
   ⟨17, true, 65453, [], 0x0c5f⟩,
   ⟨17, true, 65459, [], 0x0c63⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at133p9l8batch0Ok : proved 133 802 9 8 at133p9l8batch0 := by
  apply History.verify_sound (p := prefix9p8u133) prefix9p8u133Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at133p9l8m18r65457 : Cell 133 802 9 8 18 true 65457 :=
  at133p9l8batch0Ok.1

theorem at133p9l8m18r65453 : Cell 133 802 9 8 18 true 65453 :=
  at133p9l8batch0Ok.2.1

theorem at133p9l8m18r65459 : Cell 133 802 9 8 18 true 65459 :=
  at133p9l8batch0Ok.2.2.1

theorem at133p9l8m18r65461 : Cell 133 802 9 8 18 true 65461 :=
  (Cell.halves (i := 9) (l := 8) at133p18l9m18r65461 at133p19l9m18r65461)

end CollatzLocal.Narrow.TwinClaim
end
