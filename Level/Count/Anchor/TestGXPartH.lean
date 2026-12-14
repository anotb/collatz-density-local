module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixO
public import Level.Count.Anchor.TestGXPartG

/-! # The unmarked estimate at binary skip 205 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at205p5l8batch0 : List Branch :=
  [⟨17, false, 65416, [], 0x0f8f⟩,
   ⟨17, false, 65420, [], 0x0092⟩,
   ⟨17, false, 65418, [], 0x0092⟩,
   ⟨17, false, 65422, [], 0x0092⟩,
   ⟨17, false, 65425, [], 0x0092⟩,
   ⟨17, false, 65417, [], 0x1091⟩,
   ⟨17, true, 65416, [], 0x0f91⟩,
   ⟨17, true, 65420, [], 0x0092⟩,
   ⟨17, true, 65426, [], 0x0092⟩,
   ⟨17, true, 65418, [], 0x0092⟩,
   ⟨17, true, 65422, [], 0x0092⟩,
   ⟨17, true, 65425, [], 0x0092⟩,
   ⟨17, true, 65415, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p5l8batch0Ok : proved 205 823 5 8 at205p5l8batch0 := by
  apply History.verify_sound (p := prefix5p8u205) prefix5p8u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at205p5l8a18r65416 : Cell 205 823 5 8 18 false 65416 :=
  at205p5l8batch0Ok.1

theorem at205p5l8a18r65420 : Cell 205 823 5 8 18 false 65420 :=
  at205p5l8batch0Ok.2.1

theorem at205p5l8a18r65418 : Cell 205 823 5 8 18 false 65418 :=
  at205p5l8batch0Ok.2.2.1

theorem at205p5l8a18r65422 : Cell 205 823 5 8 18 false 65422 :=
  at205p5l8batch0Ok.2.2.2.1

theorem at205p5l8a18r65425 : Cell 205 823 5 8 18 false 65425 :=
  at205p5l8batch0Ok.2.2.2.2.1

theorem at205p5l8a18r65417 : Cell 205 823 5 8 18 false 65417 :=
  at205p5l8batch0Ok.2.2.2.2.2.1

theorem at205p5l8m18r65416 : Cell 205 823 5 8 18 true 65416 :=
  at205p5l8batch0Ok.2.2.2.2.2.2.1

theorem at205p5l8m18r65420 : Cell 205 823 5 8 18 true 65420 :=
  at205p5l8batch0Ok.2.2.2.2.2.2.2.1

theorem at205p5l8m18r65426 : Cell 205 823 5 8 18 true 65426 :=
  at205p5l8batch0Ok.2.2.2.2.2.2.2.2.1

theorem at205p5l8m18r65418 : Cell 205 823 5 8 18 true 65418 :=
  at205p5l8batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at205p5l8m18r65422 : Cell 205 823 5 8 18 true 65422 :=
  at205p5l8batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at205p5l8m18r65425 : Cell 205 823 5 8 18 true 65425 :=
  at205p5l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p5l8m18r65415 : Cell 205 823 5 8 18 true 65415 :=
  at205p5l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p5l8a18r65424 : Cell 205 823 5 8 18 false 65424 :=
  (Cell.halves (i := 5) (l := 8) at205p10l9a18r65424 at205p11l9a18r65424)

theorem at205p5l8a18r65421 : Cell 205 823 5 8 18 false 65421 :=
  (Cell.halves (i := 5) (l := 8) at205p10l9a18r65421 at205p11l9a18r65421)

theorem at205p5l8a18r65419 : Cell 205 823 5 8 18 false 65419 :=
  (Cell.halves (i := 5) (l := 8) at205p10l9a18r65419 at205p11l9a18r65419)

theorem at205p5l8a18r65423 : Cell 205 823 5 8 18 false 65423 :=
  (Cell.halves (i := 5) (l := 8) at205p10l9a18r65423 at205p11l9a18r65423)

theorem at205p5l8m18r65417 : Cell 205 823 5 8 18 true 65417 :=
  (Cell.halves (i := 5) (l := 8) at205p10l9m18r65417 at205p11l9m18r65417)

theorem at205p5l8m18r65421 : Cell 205 823 5 8 18 true 65421 :=
  (Cell.halves (i := 5) (l := 8) at205p10l9m18r65421 at205p11l9m18r65421)

theorem at205p5l8m18r65419 : Cell 205 823 5 8 18 true 65419 :=
  (Cell.halves (i := 5) (l := 8) at205p10l9m18r65419 at205p11l9m18r65419)

theorem at205p5l8m18r65423 : Cell 205 823 5 8 18 true 65423 :=
  (Cell.halves (i := 5) (l := 8) at205p10l9m18r65423 at205p11l9m18r65423)

end CollatzLocal.Narrow.TwinClaim
end
