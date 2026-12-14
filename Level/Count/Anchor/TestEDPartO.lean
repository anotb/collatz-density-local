module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBA
public import Level.Count.Angles.PrefixBB
public import Level.Count.Angles.PrefixAE
public import Level.Count.Angles.PrefixAI

/-! # The unmarked estimate at binary skip 133 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at133p16l10batch0 : List Branch :=
  [⟨17, false, 65457, [], 0x0c61⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at133p16l10batch0Ok : proved 133 802 16 10 at133p16l10batch0 := by
  apply History.verify_sound (p := prefix16p10u133) prefix16p10u133Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at133p16l10a18r65457 : Cell 133 802 16 10 18 false 65457 :=
  at133p16l10batch0Ok.1

private def at133p17l10batch0 : List Branch :=
  [⟨17, false, 65457, [], 0x0a66⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at133p17l10batch0Ok : proved 133 802 17 10 at133p17l10batch0 := by
  apply History.verify_sound (p := prefix17p10u133) prefix17p10u133Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at133p17l10a18r65457 : Cell 133 802 17 10 18 false 65457 :=
  at133p17l10batch0Ok.1

private def at133p8l9batch0 : List Branch :=
  [⟨17, true, 65460, [], 0x0c65⟩,
   ⟨17, true, 65458, [], 0x0c65⟩,
   ⟨17, true, 65457, [], 0x0d63⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at133p8l9batch0Ok : proved 133 802 8 9 at133p8l9batch0 := by
  apply History.verify_sound (p := prefix8p9u133) prefix8p9u133Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at133p8l9m18r65460 : Cell 133 802 8 9 18 true 65460 :=
  at133p8l9batch0Ok.1

theorem at133p8l9m18r65458 : Cell 133 802 8 9 18 true 65458 :=
  at133p8l9batch0Ok.2.1

theorem at133p8l9m18r65457 : Cell 133 802 8 9 18 true 65457 :=
  at133p8l9batch0Ok.2.2.1

theorem at133p8l9a18r65457 : Cell 133 802 8 9 18 false 65457 :=
  (Cell.halves (i := 8) (l := 9) at133p16l10a18r65457 at133p17l10a18r65457)

private def at133p9l9batch0 : List Branch :=
  [⟨17, false, 65457, [], 0x0b65⟩,
   ⟨17, true, 65460, [], 0x0d64⟩,
   ⟨17, true, 65458, [], 0x0d63⟩,
   ⟨17, true, 65457, [], 0x0c65⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at133p9l9batch0Ok : proved 133 802 9 9 at133p9l9batch0 := by
  apply History.verify_sound (p := prefix9p9u133) prefix9p9u133Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at133p9l9a18r65457 : Cell 133 802 9 9 18 false 65457 :=
  at133p9l9batch0Ok.1

theorem at133p9l9m18r65460 : Cell 133 802 9 9 18 true 65460 :=
  at133p9l9batch0Ok.2.1

theorem at133p9l9m18r65458 : Cell 133 802 9 9 18 true 65458 :=
  at133p9l9batch0Ok.2.2.1

theorem at133p9l9m18r65457 : Cell 133 802 9 9 18 true 65457 :=
  at133p9l9batch0Ok.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
