module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixCD
public import Level.Count.Angles.PrefixCE
public import Level.Count.Angles.PrefixCG
public import Level.Count.Angles.PrefixBQ
public import Level.Count.Angles.PrefixAD
public import Level.Count.Angles.PrefixCY
public import Level.Count.Angles.PrefixCZ
public import Level.Count.Angles.PrefixAH

/-! # The unmarked estimate at binary skip 157 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at157p32l10batch0 : List Branch :=
  [⟨17, true, 65448, [], 0x0c76136b0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p32l10batch0Ok : proved 157 802 32 10 at157p32l10batch0 := by
  apply History.verify_sound (p := prefix32p10u157) prefix32p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at157p32l10m18r65448 : Cell 157 802 32 10 18 true 65448 :=
  at157p32l10batch0Ok.1

private def at157p33l10batch0 : List Branch :=
  [⟨17, true, 65448, [], 0x0c75⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p33l10batch0Ok : proved 157 802 33 10 at157p33l10batch0 := by
  apply History.verify_sound (p := prefix33p10u157) prefix33p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at157p33l10m18r65448 : Cell 157 802 33 10 18 true 65448 :=
  at157p33l10batch0Ok.1

private def at157p16l9batch0 : List Branch :=
  [⟨17, true, 65445, [], 0x0d74⟩,
   ⟨17, true, 65447, [], 0x0e74⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p16l9batch0Ok : proved 157 802 16 9 at157p16l9batch0 := by
  apply History.verify_sound (p := prefix16p9u157) prefix16p9u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at157p16l9m18r65445 : Cell 157 802 16 9 18 true 65445 :=
  at157p16l9batch0Ok.1

theorem at157p16l9m18r65447 : Cell 157 802 16 9 18 true 65447 :=
  at157p16l9batch0Ok.2.1

theorem at157p16l9m18r65448 : Cell 157 802 16 9 18 true 65448 :=
  (Cell.halves (i := 16) (l := 9) at157p32l10m18r65448 at157p33l10m18r65448)

private def at157p17l9batch0 : List Branch :=
  [⟨17, true, 65448, [], 0x0d74⟩,
   ⟨17, true, 65445, [], 0x0e72⟩,
   ⟨17, true, 65447, [], 0x0d74⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p17l9batch0Ok : proved 157 802 17 9 at157p17l9batch0 := by
  apply History.verify_sound (p := prefix17p9u157) prefix17p9u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at157p17l9m18r65448 : Cell 157 802 17 9 18 true 65448 :=
  at157p17l9batch0Ok.1

theorem at157p17l9m18r65445 : Cell 157 802 17 9 18 true 65445 :=
  at157p17l9batch0Ok.2.1

theorem at157p17l9m18r65447 : Cell 157 802 17 9 18 true 65447 :=
  at157p17l9batch0Ok.2.2.1

private def at157p8l8batch0 : List Branch :=
  [⟨17, false, 65448, [], 0x0d73⟩,
   ⟨17, false, 65446, [], 0x0d74⟩,
   ⟨17, false, 65445, [], 0x0c74⟩,
   ⟨17, false, 65447, [], 0x0e73⟩,
   ⟨17, true, 65444, [], 0x0d74⟩,
   ⟨17, true, 65450, [], 0x0e72⟩,
   ⟨17, true, 65446, [], 0x0f74⟩,
   ⟨17, true, 65449, [], 0x0e74⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p8l8batch0Ok : proved 157 802 8 8 at157p8l8batch0 := by
  apply History.verify_sound (p := prefix8p8u157) prefix8p8u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at157p8l8a18r65448 : Cell 157 802 8 8 18 false 65448 :=
  at157p8l8batch0Ok.1

theorem at157p8l8a18r65446 : Cell 157 802 8 8 18 false 65446 :=
  at157p8l8batch0Ok.2.1

theorem at157p8l8a18r65445 : Cell 157 802 8 8 18 false 65445 :=
  at157p8l8batch0Ok.2.2.1

theorem at157p8l8a18r65447 : Cell 157 802 8 8 18 false 65447 :=
  at157p8l8batch0Ok.2.2.2.1

theorem at157p8l8m18r65444 : Cell 157 802 8 8 18 true 65444 :=
  at157p8l8batch0Ok.2.2.2.2.1

theorem at157p8l8m18r65450 : Cell 157 802 8 8 18 true 65450 :=
  at157p8l8batch0Ok.2.2.2.2.2.1

theorem at157p8l8m18r65446 : Cell 157 802 8 8 18 true 65446 :=
  at157p8l8batch0Ok.2.2.2.2.2.2.1

theorem at157p8l8m18r65449 : Cell 157 802 8 8 18 true 65449 :=
  at157p8l8batch0Ok.2.2.2.2.2.2.2.1

theorem at157p8l8m18r65448 : Cell 157 802 8 8 18 true 65448 :=
  (Cell.halves (i := 8) (l := 8) at157p16l9m18r65448 at157p17l9m18r65448)

theorem at157p8l8m18r65445 : Cell 157 802 8 8 18 true 65445 :=
  (Cell.halves (i := 8) (l := 8) at157p16l9m18r65445 at157p17l9m18r65445)

theorem at157p8l8m18r65447 : Cell 157 802 8 8 18 true 65447 :=
  (Cell.halves (i := 8) (l := 8) at157p16l9m18r65447 at157p17l9m18r65447)

private def at157p18l9batch0 : List Branch :=
  [⟨17, true, 65449, [], 0x0e71⟩,
   ⟨17, true, 65447, [], 0x0e73⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p18l9batch0Ok : proved 157 802 18 9 at157p18l9batch0 := by
  apply History.verify_sound (p := prefix18p9u157) prefix18p9u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at157p18l9m18r65449 : Cell 157 802 18 9 18 true 65449 :=
  at157p18l9batch0Ok.1

theorem at157p18l9m18r65447 : Cell 157 802 18 9 18 true 65447 :=
  at157p18l9batch0Ok.2.1

private def at157p19l9batch0 : List Branch :=
  [⟨17, true, 65449, [], 0x0c74⟩,
   ⟨17, true, 65447, [], 0x0d74⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p19l9batch0Ok : proved 157 802 19 9 at157p19l9batch0 := by
  apply History.verify_sound (p := prefix19p9u157) prefix19p9u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at157p19l9m18r65449 : Cell 157 802 19 9 18 true 65449 :=
  at157p19l9batch0Ok.1

theorem at157p19l9m18r65447 : Cell 157 802 19 9 18 true 65447 :=
  at157p19l9batch0Ok.2.1

private def at157p9l8batch0 : List Branch :=
  [⟨17, false, 65448, [], 0x0c74⟩,
   ⟨17, false, 65446, [], 0x0d72⟩,
   ⟨17, false, 65445, [], 0x0c73⟩,
   ⟨17, false, 65447, [], 0x0c74⟩,
   ⟨17, true, 65448, [], 0x0f73⟩,
   ⟨17, true, 65444, [], 0x0d73⟩,
   ⟨17, true, 65450, [], 0x0d73⟩,
   ⟨17, true, 65446, [], 0x0f73⟩,
   ⟨17, true, 65445, [], 0x0d74⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p9l8batch0Ok : proved 157 802 9 8 at157p9l8batch0 := by
  apply History.verify_sound (p := prefix9p8u157) prefix9p8u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at157p9l8a18r65448 : Cell 157 802 9 8 18 false 65448 :=
  at157p9l8batch0Ok.1

theorem at157p9l8a18r65446 : Cell 157 802 9 8 18 false 65446 :=
  at157p9l8batch0Ok.2.1

theorem at157p9l8a18r65445 : Cell 157 802 9 8 18 false 65445 :=
  at157p9l8batch0Ok.2.2.1

theorem at157p9l8a18r65447 : Cell 157 802 9 8 18 false 65447 :=
  at157p9l8batch0Ok.2.2.2.1

theorem at157p9l8m18r65448 : Cell 157 802 9 8 18 true 65448 :=
  at157p9l8batch0Ok.2.2.2.2.1

theorem at157p9l8m18r65444 : Cell 157 802 9 8 18 true 65444 :=
  at157p9l8batch0Ok.2.2.2.2.2.1

theorem at157p9l8m18r65450 : Cell 157 802 9 8 18 true 65450 :=
  at157p9l8batch0Ok.2.2.2.2.2.2.1

theorem at157p9l8m18r65446 : Cell 157 802 9 8 18 true 65446 :=
  at157p9l8batch0Ok.2.2.2.2.2.2.2.1

theorem at157p9l8m18r65445 : Cell 157 802 9 8 18 true 65445 :=
  at157p9l8batch0Ok.2.2.2.2.2.2.2.2.1

theorem at157p9l8m18r65449 : Cell 157 802 9 8 18 true 65449 :=
  (Cell.halves (i := 9) (l := 8) at157p18l9m18r65449 at157p19l9m18r65449)

theorem at157p9l8m18r65447 : Cell 157 802 9 8 18 true 65447 :=
  (Cell.halves (i := 9) (l := 8) at157p18l9m18r65447 at157p19l9m18r65447)

end CollatzLocal.Narrow.TwinClaim
end
