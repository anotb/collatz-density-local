module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAC
public import Level.Count.Anchor.TestGXPartQ
public import Level.Count.Angles.PrefixAG

/-! # The unmarked estimate at binary skip 205 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at205p8l7batch0 : List Branch :=
  [⟨17, false, 65420, [], 0x0d90⟩,
   ⟨17, false, 65422, [], 0x0d90⟩,
   ⟨17, false, 65421, [], 0x0d91⟩,
   ⟨17, false, 65423, [], 0x0c91⟩,
   ⟨17, true, 65424, [], 0x0e8f⟩,
   ⟨17, true, 65420, [], 0x0f8f⟩,
   ⟨17, true, 65421, [], 0x0e91⟩,
   ⟨17, true, 65419, [], 0x0d91⟩,
   ⟨17, true, 65423, [], 0x0e91⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p8l7batch0Ok : proved 205 823 8 7 at205p8l7batch0 := by
  apply History.verify_sound (p := prefix8p7u205) prefix8p7u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at205p8l7a18r65420 : Cell 205 823 8 7 18 false 65420 :=
  at205p8l7batch0Ok.1

theorem at205p8l7a18r65422 : Cell 205 823 8 7 18 false 65422 :=
  at205p8l7batch0Ok.2.1

theorem at205p8l7a18r65421 : Cell 205 823 8 7 18 false 65421 :=
  at205p8l7batch0Ok.2.2.1

theorem at205p8l7a18r65423 : Cell 205 823 8 7 18 false 65423 :=
  at205p8l7batch0Ok.2.2.2.1

theorem at205p8l7m18r65424 : Cell 205 823 8 7 18 true 65424 :=
  at205p8l7batch0Ok.2.2.2.2.1

theorem at205p8l7m18r65420 : Cell 205 823 8 7 18 true 65420 :=
  at205p8l7batch0Ok.2.2.2.2.2.1

theorem at205p8l7m18r65421 : Cell 205 823 8 7 18 true 65421 :=
  at205p8l7batch0Ok.2.2.2.2.2.2.1

theorem at205p8l7m18r65419 : Cell 205 823 8 7 18 true 65419 :=
  at205p8l7batch0Ok.2.2.2.2.2.2.2.1

theorem at205p8l7m18r65423 : Cell 205 823 8 7 18 true 65423 :=
  at205p8l7batch0Ok.2.2.2.2.2.2.2.2.1

theorem at205p8l7m18r65422 : Cell 205 823 8 7 18 true 65422 :=
  (Cell.halves (i := 8) (l := 7) at205p16l8m18r65422 at205p17l8m18r65422)

private def at205p9l7batch0 : List Branch :=
  [⟨17, false, 65420, [], 0x0c91⟩,
   ⟨17, false, 65422, [], 0x0c91⟩,
   ⟨17, false, 65421, [], 0x0c91⟩,
   ⟨17, false, 65423, [], 0x0c91⟩,
   ⟨17, true, 65424, [], 0x0d91⟩,
   ⟨17, true, 65420, [], 0x0092⟩,
   ⟨17, true, 65422, [], 0x0092⟩,
   ⟨17, true, 65421, [], 0x0e90⟩,
   ⟨17, true, 65419, [], 0x0d90⟩,
   ⟨17, true, 65423, [], 0x0e90⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p9l7batch0Ok : proved 205 823 9 7 at205p9l7batch0 := by
  apply History.verify_sound (p := prefix9p7u205) prefix9p7u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at205p9l7a18r65420 : Cell 205 823 9 7 18 false 65420 :=
  at205p9l7batch0Ok.1

theorem at205p9l7a18r65422 : Cell 205 823 9 7 18 false 65422 :=
  at205p9l7batch0Ok.2.1

theorem at205p9l7a18r65421 : Cell 205 823 9 7 18 false 65421 :=
  at205p9l7batch0Ok.2.2.1

theorem at205p9l7a18r65423 : Cell 205 823 9 7 18 false 65423 :=
  at205p9l7batch0Ok.2.2.2.1

theorem at205p9l7m18r65424 : Cell 205 823 9 7 18 true 65424 :=
  at205p9l7batch0Ok.2.2.2.2.1

theorem at205p9l7m18r65420 : Cell 205 823 9 7 18 true 65420 :=
  at205p9l7batch0Ok.2.2.2.2.2.1

theorem at205p9l7m18r65422 : Cell 205 823 9 7 18 true 65422 :=
  at205p9l7batch0Ok.2.2.2.2.2.2.1

theorem at205p9l7m18r65421 : Cell 205 823 9 7 18 true 65421 :=
  at205p9l7batch0Ok.2.2.2.2.2.2.2.1

theorem at205p9l7m18r65419 : Cell 205 823 9 7 18 true 65419 :=
  at205p9l7batch0Ok.2.2.2.2.2.2.2.2.1

theorem at205p9l7m18r65423 : Cell 205 823 9 7 18 true 65423 :=
  at205p9l7batch0Ok.2.2.2.2.2.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
