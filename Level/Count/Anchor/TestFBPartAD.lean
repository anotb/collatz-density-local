module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAC
public import Level.Count.Angles.PrefixAG

/-! # The unmarked estimate at binary skip 157 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at157p8l7batch0 : List Branch :=
  [⟨17, true, 65448, [], 0x0c73⟩,
   ⟨17, true, 65446, [], 0x0c73⟩,
   ⟨17, true, 65449, [], 0x0c73⟩,
   ⟨17, true, 65445, [], 0x0c73⟩,
   ⟨17, true, 65447, [], 0x0e71⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p8l7batch0Ok : proved 157 802 8 7 at157p8l7batch0 := by
  apply History.verify_sound (p := prefix8p7u157) prefix8p7u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at157p8l7m18r65448 : Cell 157 802 8 7 18 true 65448 :=
  at157p8l7batch0Ok.1

theorem at157p8l7m18r65446 : Cell 157 802 8 7 18 true 65446 :=
  at157p8l7batch0Ok.2.1

theorem at157p8l7m18r65449 : Cell 157 802 8 7 18 true 65449 :=
  at157p8l7batch0Ok.2.2.1

theorem at157p8l7m18r65445 : Cell 157 802 8 7 18 true 65445 :=
  at157p8l7batch0Ok.2.2.2.1

theorem at157p8l7m18r65447 : Cell 157 802 8 7 18 true 65447 :=
  at157p8l7batch0Ok.2.2.2.2.1

private def at157p9l7batch0 : List Branch :=
  [⟨17, true, 65448, [], 0x0c72⟩,
   ⟨17, true, 65446, [], 0x0c73⟩,
   ⟨17, true, 65449, [], 0x0c72⟩,
   ⟨17, true, 65445, [], 0x0c71⟩,
   ⟨17, true, 65447, [], 0x0c73⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p9l7batch0Ok : proved 157 802 9 7 at157p9l7batch0 := by
  apply History.verify_sound (p := prefix9p7u157) prefix9p7u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at157p9l7m18r65448 : Cell 157 802 9 7 18 true 65448 :=
  at157p9l7batch0Ok.1

theorem at157p9l7m18r65446 : Cell 157 802 9 7 18 true 65446 :=
  at157p9l7batch0Ok.2.1

theorem at157p9l7m18r65449 : Cell 157 802 9 7 18 true 65449 :=
  at157p9l7batch0Ok.2.2.1

theorem at157p9l7m18r65445 : Cell 157 802 9 7 18 true 65445 :=
  at157p9l7batch0Ok.2.2.2.1

theorem at157p9l7m18r65447 : Cell 157 802 9 7 18 true 65447 :=
  at157p9l7batch0Ok.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
