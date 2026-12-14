module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAD
public import Level.Count.Angles.PrefixCY
public import Level.Count.Angles.PrefixDC
public import Level.Count.Angles.PrefixDD
public import Level.Count.Angles.PrefixAH

/-! # The unmarked estimate at binary skip 141 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at141p8l8batch0 : List Branch :=
  [⟨17, true, 65456, [], 0x0d69⟩,
   ⟨17, true, 65448, [], 0x0a69⟩,
   ⟨17, true, 65455, [], 0x0c6a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p8l8batch0Ok : proved 141 802 8 8 at141p8l8batch0 := by
  apply History.verify_sound (p := prefix8p8u141) prefix8p8u141Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at141p8l8m18r65456 : Cell 141 802 8 8 18 true 65456 :=
  at141p8l8batch0Ok.1

theorem at141p8l8m18r65448 : Cell 141 802 8 8 18 true 65448 :=
  at141p8l8batch0Ok.2.1

theorem at141p8l8m18r65455 : Cell 141 802 8 8 18 true 65455 :=
  at141p8l8batch0Ok.2.2.1

private def at141p18l9batch0 : List Branch :=
  [⟨17, true, 65456, [], 0x0b6a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p18l9batch0Ok : proved 141 802 18 9 at141p18l9batch0 := by
  apply History.verify_sound (p := prefix18p9u141) prefix18p9u141Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at141p18l9m18r65456 : Cell 141 802 18 9 18 true 65456 :=
  at141p18l9batch0Ok.1

private def at141p38l10batch0 : List Branch :=
  [⟨17, true, 65456, [], 0x0a6b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p38l10batch0Ok : proved 141 802 38 10 at141p38l10batch0 := by
  apply History.verify_sound (p := prefix38p10u141) prefix38p10u141Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at141p38l10m18r65456 : Cell 141 802 38 10 18 true 65456 :=
  at141p38l10batch0Ok.1

private def at141p39l10batch0 : List Branch :=
  [⟨17, true, 65456, [], 0x0e64⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p39l10batch0Ok : proved 141 802 39 10 at141p39l10batch0 := by
  apply History.verify_sound (p := prefix39p10u141) prefix39p10u141Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at141p39l10m18r65456 : Cell 141 802 39 10 18 true 65456 :=
  at141p39l10batch0Ok.1

private def at141p9l8batch0 : List Branch :=
  [⟨17, true, 65448, [], 0x0c64⟩,
   ⟨17, true, 65455, [], 0x0c69⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p9l8batch0Ok : proved 141 802 9 8 at141p9l8batch0 := by
  apply History.verify_sound (p := prefix9p8u141) prefix9p8u141Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at141p9l8m18r65448 : Cell 141 802 9 8 18 true 65448 :=
  at141p9l8batch0Ok.1

theorem at141p9l8m18r65455 : Cell 141 802 9 8 18 true 65455 :=
  at141p9l8batch0Ok.2.1

theorem at141p9l8m18r65456 : Cell 141 802 9 8 18 true 65456 :=
  (Cell.halves (i := 9) (l := 8) at141p18l9m18r65456 (Cell.halves (i := 19) (l := 9) at141p38l10m18r65456 at141p39l10m18r65456))

end CollatzLocal.Narrow.TwinClaim
end
