module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBA
public import Level.Count.Angles.PrefixBB
public import Level.Count.Angles.PrefixAE
public import Level.Count.Angles.PrefixBR
public import Level.Count.Angles.PrefixBT
public import Level.Count.Angles.PrefixAI
public import Level.Count.Angles.PrefixCH

/-! # The unmarked estimate at binary skip 157 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at157p16l10batch0 : List Branch :=
  [⟨17, false, 65446, [], 0x0d77166c0000156c0000146c0000136c0000⟩,
   ⟨17, false, 65445, [], 0x0e74⟩,
   ⟨17, false, 65447, [], 0x0e75⟩,
   ⟨17, true, 65448, [], 0x0e76146c0000136c0000⟩,
   ⟨17, true, 65446, [], 0x0e77156c0000146c0000136c0000⟩,
   ⟨17, true, 65449, [], 0x0e75⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p16l10batch0Ok : proved 157 802 16 10 at157p16l10batch0 := by
  apply History.verify_sound (p := prefix16p10u157) prefix16p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at157p16l10a18r65446 : Cell 157 802 16 10 18 false 65446 :=
  at157p16l10batch0Ok.1

theorem at157p16l10a18r65445 : Cell 157 802 16 10 18 false 65445 :=
  at157p16l10batch0Ok.2.1

theorem at157p16l10a18r65447 : Cell 157 802 16 10 18 false 65447 :=
  at157p16l10batch0Ok.2.2.1

theorem at157p16l10m18r65448 : Cell 157 802 16 10 18 true 65448 :=
  at157p16l10batch0Ok.2.2.2.1

theorem at157p16l10m18r65446 : Cell 157 802 16 10 18 true 65446 :=
  at157p16l10batch0Ok.2.2.2.2.1

theorem at157p16l10m18r65449 : Cell 157 802 16 10 18 true 65449 :=
  at157p16l10batch0Ok.2.2.2.2.2.1

private def at157p16l10batch1 : List Branch :=
  [⟨17, true, 65445, [], 0x0e76146c0000136c0000⟩,
   ⟨17, true, 65447, [], 0x0f76136c0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p16l10batch1Ok : proved 157 802 16 10 at157p16l10batch1 := by
  apply History.verify_sound (p := prefix16p10u157) prefix16p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at157p16l10m18r65445 : Cell 157 802 16 10 18 true 65445 :=
  at157p16l10batch1Ok.1

theorem at157p16l10m18r65447 : Cell 157 802 16 10 18 true 65447 :=
  at157p16l10batch1Ok.2.1

private def at157p17l10batch0 : List Branch :=
  [⟨17, false, 65446, [], 0x0d75⟩,
   ⟨17, false, 65445, [], 0x0d75⟩,
   ⟨17, false, 65447, [], 0x0e74⟩,
   ⟨17, true, 65448, [], 0x0e75⟩,
   ⟨17, true, 65446, [], 0x0e76146c0000136c0000⟩,
   ⟨17, true, 65449, [], 0x0d76136c0000⟩,
   ⟨17, true, 65445, [], 0x0e75⟩,
   ⟨17, true, 65447, [], 0x0e76146c0000136c0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p17l10batch0Ok : proved 157 802 17 10 at157p17l10batch0 := by
  apply History.verify_sound (p := prefix17p10u157) prefix17p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at157p17l10a18r65446 : Cell 157 802 17 10 18 false 65446 :=
  at157p17l10batch0Ok.1

theorem at157p17l10a18r65445 : Cell 157 802 17 10 18 false 65445 :=
  at157p17l10batch0Ok.2.1

theorem at157p17l10a18r65447 : Cell 157 802 17 10 18 false 65447 :=
  at157p17l10batch0Ok.2.2.1

theorem at157p17l10m18r65448 : Cell 157 802 17 10 18 true 65448 :=
  at157p17l10batch0Ok.2.2.2.1

theorem at157p17l10m18r65446 : Cell 157 802 17 10 18 true 65446 :=
  at157p17l10batch0Ok.2.2.2.2.1

theorem at157p17l10m18r65449 : Cell 157 802 17 10 18 true 65449 :=
  at157p17l10batch0Ok.2.2.2.2.2.1

theorem at157p17l10m18r65445 : Cell 157 802 17 10 18 true 65445 :=
  at157p17l10batch0Ok.2.2.2.2.2.2.1

theorem at157p17l10m18r65447 : Cell 157 802 17 10 18 true 65447 :=
  at157p17l10batch0Ok.2.2.2.2.2.2.2.1

private def at157p8l9batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0c74⟩,
   ⟨17, false, 65448, [], 0x0e74⟩,
   ⟨17, false, 65444, [], 0x0e74⟩,
   ⟨17, false, 65442, [], 0x0c74⟩,
   ⟨17, false, 65450, [], 0x0c74⟩,
   ⟨17, false, 65449, [], 0x0d74⟩,
   ⟨17, false, 65443, [], 0x0d74⟩,
   ⟨17, false, 65451, [], 0x0e6c⟩,
   ⟨17, true, 65444, [], 0x0e75⟩,
   ⟨17, true, 65442, [], 0x0d74⟩,
   ⟨17, true, 65450, [], 0x0e74⟩,
   ⟨17, true, 65441, [], 0x0c74⟩,
   ⟨17, true, 65443, [], 0x0e74⟩,
   ⟨17, true, 65451, [], 0x0d72⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p8l9batch0Ok : proved 157 802 8 9 at157p8l9batch0 := by
  apply History.verify_sound (p := prefix8p9u157) prefix8p9u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at157p8l9a18r65440 : Cell 157 802 8 9 18 false 65440 :=
  at157p8l9batch0Ok.1

theorem at157p8l9a18r65448 : Cell 157 802 8 9 18 false 65448 :=
  at157p8l9batch0Ok.2.1

theorem at157p8l9a18r65444 : Cell 157 802 8 9 18 false 65444 :=
  at157p8l9batch0Ok.2.2.1

theorem at157p8l9a18r65442 : Cell 157 802 8 9 18 false 65442 :=
  at157p8l9batch0Ok.2.2.2.1

theorem at157p8l9a18r65450 : Cell 157 802 8 9 18 false 65450 :=
  at157p8l9batch0Ok.2.2.2.2.1

theorem at157p8l9a18r65449 : Cell 157 802 8 9 18 false 65449 :=
  at157p8l9batch0Ok.2.2.2.2.2.1

theorem at157p8l9a18r65443 : Cell 157 802 8 9 18 false 65443 :=
  at157p8l9batch0Ok.2.2.2.2.2.2.1

theorem at157p8l9a18r65451 : Cell 157 802 8 9 18 false 65451 :=
  at157p8l9batch0Ok.2.2.2.2.2.2.2.1

theorem at157p8l9m18r65444 : Cell 157 802 8 9 18 true 65444 :=
  at157p8l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at157p8l9m18r65442 : Cell 157 802 8 9 18 true 65442 :=
  at157p8l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at157p8l9m18r65450 : Cell 157 802 8 9 18 true 65450 :=
  at157p8l9batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at157p8l9m18r65441 : Cell 157 802 8 9 18 true 65441 :=
  at157p8l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at157p8l9m18r65443 : Cell 157 802 8 9 18 true 65443 :=
  at157p8l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at157p8l9m18r65451 : Cell 157 802 8 9 18 true 65451 :=
  at157p8l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at157p8l9a18r65446 : Cell 157 802 8 9 18 false 65446 :=
  (Cell.halves (i := 8) (l := 9) at157p16l10a18r65446 at157p17l10a18r65446)

theorem at157p8l9a18r65445 : Cell 157 802 8 9 18 false 65445 :=
  (Cell.halves (i := 8) (l := 9) at157p16l10a18r65445 at157p17l10a18r65445)

theorem at157p8l9a18r65447 : Cell 157 802 8 9 18 false 65447 :=
  (Cell.halves (i := 8) (l := 9) at157p16l10a18r65447 at157p17l10a18r65447)

theorem at157p8l9m18r65448 : Cell 157 802 8 9 18 true 65448 :=
  (Cell.halves (i := 8) (l := 9) at157p16l10m18r65448 at157p17l10m18r65448)

theorem at157p8l9m18r65446 : Cell 157 802 8 9 18 true 65446 :=
  (Cell.halves (i := 8) (l := 9) at157p16l10m18r65446 at157p17l10m18r65446)

theorem at157p8l9m18r65449 : Cell 157 802 8 9 18 true 65449 :=
  (Cell.halves (i := 8) (l := 9) at157p16l10m18r65449 at157p17l10m18r65449)

theorem at157p8l9m18r65445 : Cell 157 802 8 9 18 true 65445 :=
  (Cell.halves (i := 8) (l := 9) at157p16l10m18r65445 at157p17l10m18r65445)

theorem at157p8l9m18r65447 : Cell 157 802 8 9 18 true 65447 :=
  (Cell.halves (i := 8) (l := 9) at157p16l10m18r65447 at157p17l10m18r65447)

private def at157p18l10batch0 : List Branch :=
  [⟨17, false, 65446, [], 0x0e74⟩,
   ⟨17, false, 65445, [], 0x0e73⟩,
   ⟨17, true, 65448, [], 0x0e75⟩,
   ⟨17, true, 65444, [], 0x0e73⟩,
   ⟨17, true, 65446, [], 0x0e76136c0000⟩,
   ⟨17, true, 65445, [], 0x0e75136c0000⟩,
   ⟨17, true, 65447, [], 0x0e77156c0000146c0000136c0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p18l10batch0Ok : proved 157 802 18 10 at157p18l10batch0 := by
  apply History.verify_sound (p := prefix18p10u157) prefix18p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at157p18l10a18r65446 : Cell 157 802 18 10 18 false 65446 :=
  at157p18l10batch0Ok.1

theorem at157p18l10a18r65445 : Cell 157 802 18 10 18 false 65445 :=
  at157p18l10batch0Ok.2.1

theorem at157p18l10m18r65448 : Cell 157 802 18 10 18 true 65448 :=
  at157p18l10batch0Ok.2.2.1

theorem at157p18l10m18r65444 : Cell 157 802 18 10 18 true 65444 :=
  at157p18l10batch0Ok.2.2.2.1

theorem at157p18l10m18r65446 : Cell 157 802 18 10 18 true 65446 :=
  at157p18l10batch0Ok.2.2.2.2.1

theorem at157p18l10m18r65445 : Cell 157 802 18 10 18 true 65445 :=
  at157p18l10batch0Ok.2.2.2.2.2.1

theorem at157p18l10m18r65447 : Cell 157 802 18 10 18 true 65447 :=
  at157p18l10batch0Ok.2.2.2.2.2.2.1

private def at157p19l10batch0 : List Branch :=
  [⟨17, false, 65446, [], 0x0d75⟩,
   ⟨17, false, 65445, [], 0x0d75⟩,
   ⟨17, true, 65448, [], 0x0e75136c0000⟩,
   ⟨17, true, 65444, [], 0x0d75⟩,
   ⟨17, true, 65446, [], 0x0d77166c0000156c0000146c0000136c0000⟩,
   ⟨17, true, 65445, [], 0x0e75⟩,
   ⟨17, true, 65447, [], 0x0e76136c0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p19l10batch0Ok : proved 157 802 19 10 at157p19l10batch0 := by
  apply History.verify_sound (p := prefix19p10u157) prefix19p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at157p19l10a18r65446 : Cell 157 802 19 10 18 false 65446 :=
  at157p19l10batch0Ok.1

theorem at157p19l10a18r65445 : Cell 157 802 19 10 18 false 65445 :=
  at157p19l10batch0Ok.2.1

theorem at157p19l10m18r65448 : Cell 157 802 19 10 18 true 65448 :=
  at157p19l10batch0Ok.2.2.1

theorem at157p19l10m18r65444 : Cell 157 802 19 10 18 true 65444 :=
  at157p19l10batch0Ok.2.2.2.1

theorem at157p19l10m18r65446 : Cell 157 802 19 10 18 true 65446 :=
  at157p19l10batch0Ok.2.2.2.2.1

theorem at157p19l10m18r65445 : Cell 157 802 19 10 18 true 65445 :=
  at157p19l10batch0Ok.2.2.2.2.2.1

theorem at157p19l10m18r65447 : Cell 157 802 19 10 18 true 65447 :=
  at157p19l10batch0Ok.2.2.2.2.2.2.1

private def at157p9l9batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0b74⟩,
   ⟨17, false, 65448, [], 0x0e74⟩,
   ⟨17, false, 65444, [], 0x0d74⟩,
   ⟨17, false, 65442, [], 0x0e70⟩,
   ⟨17, false, 65450, [], 0x0c74⟩,
   ⟨17, false, 65449, [], 0x0c75⟩,
   ⟨17, false, 65443, [], 0x0e72⟩,
   ⟨17, false, 65451, [], 0x0e6c⟩,
   ⟨17, false, 65447, [], 0x0e75⟩,
   ⟨17, true, 65442, [], 0x0d74⟩,
   ⟨17, true, 65450, [], 0x0e73⟩,
   ⟨17, true, 65441, [], 0x0c75⟩,
   ⟨17, true, 65449, [], 0x0e74⟩,
   ⟨17, true, 65443, [], 0x0e74⟩,
   ⟨17, true, 65451, [], 0x0c74⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p9l9batch0Ok : proved 157 802 9 9 at157p9l9batch0 := by
  apply History.verify_sound (p := prefix9p9u157) prefix9p9u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at157p9l9a18r65440 : Cell 157 802 9 9 18 false 65440 :=
  at157p9l9batch0Ok.1

theorem at157p9l9a18r65448 : Cell 157 802 9 9 18 false 65448 :=
  at157p9l9batch0Ok.2.1

theorem at157p9l9a18r65444 : Cell 157 802 9 9 18 false 65444 :=
  at157p9l9batch0Ok.2.2.1

theorem at157p9l9a18r65442 : Cell 157 802 9 9 18 false 65442 :=
  at157p9l9batch0Ok.2.2.2.1

theorem at157p9l9a18r65450 : Cell 157 802 9 9 18 false 65450 :=
  at157p9l9batch0Ok.2.2.2.2.1

theorem at157p9l9a18r65449 : Cell 157 802 9 9 18 false 65449 :=
  at157p9l9batch0Ok.2.2.2.2.2.1

theorem at157p9l9a18r65443 : Cell 157 802 9 9 18 false 65443 :=
  at157p9l9batch0Ok.2.2.2.2.2.2.1

theorem at157p9l9a18r65451 : Cell 157 802 9 9 18 false 65451 :=
  at157p9l9batch0Ok.2.2.2.2.2.2.2.1

theorem at157p9l9a18r65447 : Cell 157 802 9 9 18 false 65447 :=
  at157p9l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at157p9l9m18r65442 : Cell 157 802 9 9 18 true 65442 :=
  at157p9l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at157p9l9m18r65450 : Cell 157 802 9 9 18 true 65450 :=
  at157p9l9batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at157p9l9m18r65441 : Cell 157 802 9 9 18 true 65441 :=
  at157p9l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at157p9l9m18r65449 : Cell 157 802 9 9 18 true 65449 :=
  at157p9l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at157p9l9m18r65443 : Cell 157 802 9 9 18 true 65443 :=
  at157p9l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at157p9l9m18r65451 : Cell 157 802 9 9 18 true 65451 :=
  at157p9l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at157p9l9a18r65446 : Cell 157 802 9 9 18 false 65446 :=
  (Cell.halves (i := 9) (l := 9) at157p18l10a18r65446 at157p19l10a18r65446)

theorem at157p9l9a18r65445 : Cell 157 802 9 9 18 false 65445 :=
  (Cell.halves (i := 9) (l := 9) at157p18l10a18r65445 at157p19l10a18r65445)

theorem at157p9l9m18r65448 : Cell 157 802 9 9 18 true 65448 :=
  (Cell.halves (i := 9) (l := 9) at157p18l10m18r65448 at157p19l10m18r65448)

theorem at157p9l9m18r65444 : Cell 157 802 9 9 18 true 65444 :=
  (Cell.halves (i := 9) (l := 9) at157p18l10m18r65444 at157p19l10m18r65444)

theorem at157p9l9m18r65446 : Cell 157 802 9 9 18 true 65446 :=
  (Cell.halves (i := 9) (l := 9) at157p18l10m18r65446 at157p19l10m18r65446)

theorem at157p9l9m18r65445 : Cell 157 802 9 9 18 true 65445 :=
  (Cell.halves (i := 9) (l := 9) at157p18l10m18r65445 at157p19l10m18r65445)

theorem at157p9l9m18r65447 : Cell 157 802 9 9 18 true 65447 :=
  (Cell.halves (i := 9) (l := 9) at157p18l10m18r65447 at157p19l10m18r65447)

private def at157p20l10batch0 : List Branch :=
  [⟨17, true, 65448, [], 0x0e75⟩,
   ⟨17, true, 65446, [], 0x0e75⟩,
   ⟨17, true, 65445, [], 0x0e75⟩,
   ⟨17, true, 65447, [], 0x0f75⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p20l10batch0Ok : proved 157 802 20 10 at157p20l10batch0 := by
  apply History.verify_sound (p := prefix20p10u157) prefix20p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at157p20l10m18r65448 : Cell 157 802 20 10 18 true 65448 :=
  at157p20l10batch0Ok.1

theorem at157p20l10m18r65446 : Cell 157 802 20 10 18 true 65446 :=
  at157p20l10batch0Ok.2.1

theorem at157p20l10m18r65445 : Cell 157 802 20 10 18 true 65445 :=
  at157p20l10batch0Ok.2.2.1

theorem at157p20l10m18r65447 : Cell 157 802 20 10 18 true 65447 :=
  at157p20l10batch0Ok.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
