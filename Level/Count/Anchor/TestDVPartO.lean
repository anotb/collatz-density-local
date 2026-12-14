module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAE
public import Level.Count.Angles.PrefixAI

/-! # The unmarked estimate at binary skip 125 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at125p8l9batch0 : List Branch :=
  [⟨17, true, 65462, [], 0x0c5e⟩,
   ⟨17, true, 65463, [], 0x0d5e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at125p8l9batch0Ok : proved 125 794 8 9 at125p8l9batch0 := by
  apply History.verify_sound (p := prefix8p9u125) prefix8p9u125Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at125p8l9m18r65462 : Cell 125 794 8 9 18 true 65462 :=
  at125p8l9batch0Ok.1

theorem at125p8l9m18r65463 : Cell 125 794 8 9 18 true 65463 :=
  at125p8l9batch0Ok.2.1

private def at125p9l9batch0 : List Branch :=
  [⟨17, true, 65462, [], 0x0b60⟩,
   ⟨17, true, 65463, [], 0x0c60⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at125p9l9batch0Ok : proved 125 794 9 9 at125p9l9batch0 := by
  apply History.verify_sound (p := prefix9p9u125) prefix9p9u125Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at125p9l9m18r65462 : Cell 125 794 9 9 18 true 65462 :=
  at125p9l9batch0Ok.1

theorem at125p9l9m18r65463 : Cell 125 794 9 9 18 true 65463 :=
  at125p9l9batch0Ok.2.1

end CollatzLocal.Narrow.TwinClaim
end
