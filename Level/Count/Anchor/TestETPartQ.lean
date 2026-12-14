module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBA
public import Level.Count.Angles.PrefixBB
public import Level.Count.Angles.PrefixAE
public import Level.Count.Angles.PrefixBR
public import Level.Count.Angles.PrefixBT
public import Level.Count.Angles.PrefixAI
public import Level.Count.Angles.PrefixCH
public import Level.Count.Angles.PrefixCI
public import Level.Count.Angles.PrefixAN
public import Level.Count.Angles.PrefixBW
public import Level.Count.Angles.PrefixBY
public import Level.Count.Angles.PrefixAQ
public import Level.Count.Angles.PrefixO

/-! # The unmarked estimate at binary skip 149 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at149p16l10batch0 : List Branch :=
  [⟨17, true, 65452, [], 0x0f6e⟩,
   ⟨17, true, 65450, [], 0x0e70⟩,
   ⟨17, true, 65449, [], 0x0d70⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p16l10batch0Ok : proved 149 802 16 10 at149p16l10batch0 := by
  apply History.verify_sound (p := prefix16p10u149) prefix16p10u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at149p16l10m18r65452 : Cell 149 802 16 10 18 true 65452 :=
  at149p16l10batch0Ok.1

theorem at149p16l10m18r65450 : Cell 149 802 16 10 18 true 65450 :=
  at149p16l10batch0Ok.2.1

theorem at149p16l10m18r65449 : Cell 149 802 16 10 18 true 65449 :=
  at149p16l10batch0Ok.2.2.1

private def at149p17l10batch0 : List Branch :=
  [⟨17, true, 65452, [], 0x0d70⟩,
   ⟨17, true, 65450, [], 0x0e6f⟩,
   ⟨17, true, 65449, [], 0x0e6e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p17l10batch0Ok : proved 149 802 17 10 at149p17l10batch0 := by
  apply History.verify_sound (p := prefix17p10u149) prefix17p10u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at149p17l10m18r65452 : Cell 149 802 17 10 18 true 65452 :=
  at149p17l10batch0Ok.1

theorem at149p17l10m18r65450 : Cell 149 802 17 10 18 true 65450 :=
  at149p17l10batch0Ok.2.1

theorem at149p17l10m18r65449 : Cell 149 802 17 10 18 true 65449 :=
  at149p17l10batch0Ok.2.2.1

private def at149p8l9batch0 : List Branch :=
  [⟨17, false, 65448, [], 0x0d6d⟩,
   ⟨17, false, 65452, [], 0x0d6f⟩,
   ⟨17, false, 65450, [], 0x0e6e⟩,
   ⟨17, false, 65454, [], 0x0c6f⟩,
   ⟨17, false, 65449, [], 0x0d6f⟩,
   ⟨17, false, 65445, [], 0x0b6f⟩,
   ⟨17, false, 65453, [], 0x0c6f⟩,
   ⟨17, false, 65451, [], 0x0e6f⟩,
   ⟨17, false, 65447, [], 0x0c6f⟩,
   ⟨17, true, 65448, [], 0x0d6f⟩,
   ⟨17, true, 65446, [], 0x0c6f⟩,
   ⟨17, true, 65454, [], 0x0e6d⟩,
   ⟨14, true, 3566, [], 0x0d67⟩,
   ⟨17, true, 65445, [], 0x0c6d⟩,
   ⟨17, true, 65453, [], 0x0d70⟩,
   ⟨17, true, 65451, [], 0x0f70⟩,
   ⟨17, true, 65447, [], 0x0c6f⟩,
   ⟨17, true, 65455, [], 0x0c70⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p8l9batch0Ok : proved 149 802 8 9 at149p8l9batch0 := by
  apply History.verify_sound (p := prefix8p9u149) prefix8p9u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at149p8l9a18r65448 : Cell 149 802 8 9 18 false 65448 :=
  at149p8l9batch0Ok.1

theorem at149p8l9a18r65452 : Cell 149 802 8 9 18 false 65452 :=
  at149p8l9batch0Ok.2.1

theorem at149p8l9a18r65450 : Cell 149 802 8 9 18 false 65450 :=
  at149p8l9batch0Ok.2.2.1

theorem at149p8l9a18r65454 : Cell 149 802 8 9 18 false 65454 :=
  at149p8l9batch0Ok.2.2.2.1

theorem at149p8l9a18r65449 : Cell 149 802 8 9 18 false 65449 :=
  at149p8l9batch0Ok.2.2.2.2.1

theorem at149p8l9a18r65445 : Cell 149 802 8 9 18 false 65445 :=
  at149p8l9batch0Ok.2.2.2.2.2.1

theorem at149p8l9a18r65453 : Cell 149 802 8 9 18 false 65453 :=
  at149p8l9batch0Ok.2.2.2.2.2.2.1

theorem at149p8l9a18r65451 : Cell 149 802 8 9 18 false 65451 :=
  at149p8l9batch0Ok.2.2.2.2.2.2.2.1

theorem at149p8l9a18r65447 : Cell 149 802 8 9 18 false 65447 :=
  at149p8l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at149p8l9m18r65448 : Cell 149 802 8 9 18 true 65448 :=
  at149p8l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at149p8l9m18r65446 : Cell 149 802 8 9 18 true 65446 :=
  at149p8l9batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at149p8l9m18r65454 : Cell 149 802 8 9 18 true 65454 :=
  at149p8l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p8l9m15r3566 : Cell 149 802 8 9 15 true 3566 :=
  at149p8l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p8l9m18r65445 : Cell 149 802 8 9 18 true 65445 :=
  at149p8l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p8l9m18r65453 : Cell 149 802 8 9 18 true 65453 :=
  at149p8l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p8l9m18r65451 : Cell 149 802 8 9 18 true 65451 :=
  at149p8l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p8l9m18r65447 : Cell 149 802 8 9 18 true 65447 :=
  at149p8l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p8l9m18r65455 : Cell 149 802 8 9 18 true 65455 :=
  at149p8l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p8l9m18r65452 : Cell 149 802 8 9 18 true 65452 :=
  (Cell.halves (i := 8) (l := 9) at149p16l10m18r65452 at149p17l10m18r65452)

theorem at149p8l9m18r65450 : Cell 149 802 8 9 18 true 65450 :=
  (Cell.halves (i := 8) (l := 9) at149p16l10m18r65450 at149p17l10m18r65450)

theorem at149p8l9m18r65449 : Cell 149 802 8 9 18 true 65449 :=
  (Cell.halves (i := 8) (l := 9) at149p16l10m18r65449 at149p17l10m18r65449)

private def at149p18l10batch0 : List Branch :=
  [⟨17, true, 65451, [], 0x0e6f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p18l10batch0Ok : proved 149 802 18 10 at149p18l10batch0 := by
  apply History.verify_sound (p := prefix18p10u149) prefix18p10u149Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at149p18l10m18r65451 : Cell 149 802 18 10 18 true 65451 :=
  at149p18l10batch0Ok.1

private def at149p19l10batch0 : List Branch :=
  [⟨17, true, 65451, [], 0x0d70⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p19l10batch0Ok : proved 149 802 19 10 at149p19l10batch0 := by
  apply History.verify_sound (p := prefix19p10u149) prefix19p10u149Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at149p19l10m18r65451 : Cell 149 802 19 10 18 true 65451 :=
  at149p19l10batch0Ok.1

private def at149p9l9batch0 : List Branch :=
  [⟨17, false, 65448, [], 0x0c6f⟩,
   ⟨17, false, 65452, [], 0x0d6f⟩,
   ⟨17, false, 65450, [], 0x0d6f⟩,
   ⟨17, false, 65454, [], 0x0b6f⟩,
   ⟨17, false, 65449, [], 0x0c6f⟩,
   ⟨17, false, 65445, [], 0x0b6f⟩,
   ⟨17, false, 65453, [], 0x0c6e⟩,
   ⟨17, false, 65451, [], 0x0d6f⟩,
   ⟨17, false, 65447, [], 0x0e6b⟩,
   ⟨17, true, 65448, [], 0x0d6f⟩,
   ⟨17, true, 65452, [], 0x0e6f⟩,
   ⟨17, true, 65450, [], 0x0e70⟩,
   ⟨17, true, 65446, [], 0x0c6e⟩,
   ⟨17, true, 65454, [], 0x0c6f⟩,
   ⟨14, true, 3566, [], 0x0d67⟩,
   ⟨17, true, 65449, [], 0x0e6f⟩,
   ⟨17, true, 65445, [], 0x0b6f⟩,
   ⟨17, true, 65453, [], 0x0e6e⟩,
   ⟨17, true, 65447, [], 0x0d6d⟩,
   ⟨17, true, 65455, [], 0x0c6e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p9l9batch0Ok : proved 149 802 9 9 at149p9l9batch0 := by
  apply History.verify_sound (p := prefix9p9u149) prefix9p9u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at149p9l9a18r65448 : Cell 149 802 9 9 18 false 65448 :=
  at149p9l9batch0Ok.1

theorem at149p9l9a18r65452 : Cell 149 802 9 9 18 false 65452 :=
  at149p9l9batch0Ok.2.1

theorem at149p9l9a18r65450 : Cell 149 802 9 9 18 false 65450 :=
  at149p9l9batch0Ok.2.2.1

theorem at149p9l9a18r65454 : Cell 149 802 9 9 18 false 65454 :=
  at149p9l9batch0Ok.2.2.2.1

theorem at149p9l9a18r65449 : Cell 149 802 9 9 18 false 65449 :=
  at149p9l9batch0Ok.2.2.2.2.1

theorem at149p9l9a18r65445 : Cell 149 802 9 9 18 false 65445 :=
  at149p9l9batch0Ok.2.2.2.2.2.1

theorem at149p9l9a18r65453 : Cell 149 802 9 9 18 false 65453 :=
  at149p9l9batch0Ok.2.2.2.2.2.2.1

theorem at149p9l9a18r65451 : Cell 149 802 9 9 18 false 65451 :=
  at149p9l9batch0Ok.2.2.2.2.2.2.2.1

theorem at149p9l9a18r65447 : Cell 149 802 9 9 18 false 65447 :=
  at149p9l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at149p9l9m18r65448 : Cell 149 802 9 9 18 true 65448 :=
  at149p9l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at149p9l9m18r65452 : Cell 149 802 9 9 18 true 65452 :=
  at149p9l9batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at149p9l9m18r65450 : Cell 149 802 9 9 18 true 65450 :=
  at149p9l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p9l9m18r65446 : Cell 149 802 9 9 18 true 65446 :=
  at149p9l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p9l9m18r65454 : Cell 149 802 9 9 18 true 65454 :=
  at149p9l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p9l9m15r3566 : Cell 149 802 9 9 15 true 3566 :=
  at149p9l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p9l9m18r65449 : Cell 149 802 9 9 18 true 65449 :=
  at149p9l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p9l9m18r65445 : Cell 149 802 9 9 18 true 65445 :=
  at149p9l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p9l9m18r65453 : Cell 149 802 9 9 18 true 65453 :=
  at149p9l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p9l9m18r65447 : Cell 149 802 9 9 18 true 65447 :=
  at149p9l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p9l9m18r65455 : Cell 149 802 9 9 18 true 65455 :=
  at149p9l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p9l9m18r65451 : Cell 149 802 9 9 18 true 65451 :=
  (Cell.halves (i := 9) (l := 9) at149p18l10m18r65451 at149p19l10m18r65451)

private def at149p20l10batch0 : List Branch :=
  [⟨17, true, 65450, [], 0x0e6e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p20l10batch0Ok : proved 149 802 20 10 at149p20l10batch0 := by
  apply History.verify_sound (p := prefix20p10u149) prefix20p10u149Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at149p20l10m18r65450 : Cell 149 802 20 10 18 true 65450 :=
  at149p20l10batch0Ok.1

private def at149p21l10batch0 : List Branch :=
  [⟨17, true, 65450, [], 0x0d70⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p21l10batch0Ok : proved 149 802 21 10 at149p21l10batch0 := by
  apply History.verify_sound (p := prefix21p10u149) prefix21p10u149Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at149p21l10m18r65450 : Cell 149 802 21 10 18 true 65450 :=
  at149p21l10batch0Ok.1

private def at149p10l9batch0 : List Branch :=
  [⟨17, false, 65452, [], 0x0d6e⟩,
   ⟨17, false, 65451, [], 0x0d6e⟩,
   ⟨17, true, 65448, [], 0x0e6d⟩,
   ⟨17, true, 65452, [], 0x0e6f⟩,
   ⟨17, true, 65449, [], 0x0d6f⟩,
   ⟨17, true, 65451, [], 0x0e6f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p10l9batch0Ok : proved 149 802 10 9 at149p10l9batch0 := by
  apply History.verify_sound (p := prefix10p9u149) prefix10p9u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at149p10l9a18r65452 : Cell 149 802 10 9 18 false 65452 :=
  at149p10l9batch0Ok.1

theorem at149p10l9a18r65451 : Cell 149 802 10 9 18 false 65451 :=
  at149p10l9batch0Ok.2.1

theorem at149p10l9m18r65448 : Cell 149 802 10 9 18 true 65448 :=
  at149p10l9batch0Ok.2.2.1

theorem at149p10l9m18r65452 : Cell 149 802 10 9 18 true 65452 :=
  at149p10l9batch0Ok.2.2.2.1

theorem at149p10l9m18r65449 : Cell 149 802 10 9 18 true 65449 :=
  at149p10l9batch0Ok.2.2.2.2.1

theorem at149p10l9m18r65451 : Cell 149 802 10 9 18 true 65451 :=
  at149p10l9batch0Ok.2.2.2.2.2.1

theorem at149p10l9m18r65450 : Cell 149 802 10 9 18 true 65450 :=
  (Cell.halves (i := 10) (l := 9) at149p20l10m18r65450 at149p21l10m18r65450)

private def at149p22l10batch0 : List Branch :=
  [⟨17, true, 65451, [], 0x0c711466000013660000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p22l10batch0Ok : proved 149 802 22 10 at149p22l10batch0 := by
  apply History.verify_sound (p := prefix22p10u149) prefix22p10u149Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at149p22l10m18r65451 : Cell 149 802 22 10 18 true 65451 :=
  at149p22l10batch0Ok.1

private def at149p23l10batch0 : List Branch :=
  [⟨17, true, 65451, [], 0x0c70⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p23l10batch0Ok : proved 149 802 23 10 at149p23l10batch0 := by
  apply History.verify_sound (p := prefix23p10u149) prefix23p10u149Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at149p23l10m18r65451 : Cell 149 802 23 10 18 true 65451 :=
  at149p23l10batch0Ok.1

private def at149p11l9batch0 : List Branch :=
  [⟨17, false, 65452, [], 0x0c6f⟩,
   ⟨17, false, 65451, [], 0x0c6f⟩,
   ⟨17, true, 65448, [], 0x0c6f⟩,
   ⟨17, true, 65452, [], 0x0e6e⟩,
   ⟨17, true, 65450, [], 0x0e6f⟩,
   ⟨17, true, 65449, [], 0x0e6d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p11l9batch0Ok : proved 149 802 11 9 at149p11l9batch0 := by
  apply History.verify_sound (p := prefix11p9u149) prefix11p9u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at149p11l9a18r65452 : Cell 149 802 11 9 18 false 65452 :=
  at149p11l9batch0Ok.1

theorem at149p11l9a18r65451 : Cell 149 802 11 9 18 false 65451 :=
  at149p11l9batch0Ok.2.1

theorem at149p11l9m18r65448 : Cell 149 802 11 9 18 true 65448 :=
  at149p11l9batch0Ok.2.2.1

theorem at149p11l9m18r65452 : Cell 149 802 11 9 18 true 65452 :=
  at149p11l9batch0Ok.2.2.2.1

theorem at149p11l9m18r65450 : Cell 149 802 11 9 18 true 65450 :=
  at149p11l9batch0Ok.2.2.2.2.1

theorem at149p11l9m18r65449 : Cell 149 802 11 9 18 true 65449 :=
  at149p11l9batch0Ok.2.2.2.2.2.1

theorem at149p11l9m18r65451 : Cell 149 802 11 9 18 true 65451 :=
  (Cell.halves (i := 11) (l := 9) at149p22l10m18r65451 at149p23l10m18r65451)

private def at149p5l8batch0 : List Branch :=
  [⟨17, false, 65448, [], 0x0d6e⟩,
   ⟨17, false, 65450, [], 0x0e6f⟩,
   ⟨17, false, 65454, [], 0x0d6c⟩,
   ⟨17, false, 65449, [], 0x0e6e⟩,
   ⟨17, false, 65445, [], 0x0c6c⟩,
   ⟨17, false, 65453, [], 0x0d6f⟩,
   ⟨17, false, 65447, [], 0x0c6f⟩,
   ⟨17, true, 65446, [], 0x0c6f⟩,
   ⟨17, true, 65454, [], 0x0e6e⟩,
   ⟨14, true, 3566, [], 0x0d66⟩,
   ⟨17, true, 65445, [], 0x0c6e⟩,
   ⟨17, true, 65453, [], 0x0f6f⟩,
   ⟨17, true, 65447, [], 0x0d6f⟩,
   ⟨17, true, 65455, [], 0x0c6f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p5l8batch0Ok : proved 149 802 5 8 at149p5l8batch0 := by
  apply History.verify_sound (p := prefix5p8u149) prefix5p8u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at149p5l8a18r65448 : Cell 149 802 5 8 18 false 65448 :=
  at149p5l8batch0Ok.1

theorem at149p5l8a18r65450 : Cell 149 802 5 8 18 false 65450 :=
  at149p5l8batch0Ok.2.1

theorem at149p5l8a18r65454 : Cell 149 802 5 8 18 false 65454 :=
  at149p5l8batch0Ok.2.2.1

theorem at149p5l8a18r65449 : Cell 149 802 5 8 18 false 65449 :=
  at149p5l8batch0Ok.2.2.2.1

theorem at149p5l8a18r65445 : Cell 149 802 5 8 18 false 65445 :=
  at149p5l8batch0Ok.2.2.2.2.1

theorem at149p5l8a18r65453 : Cell 149 802 5 8 18 false 65453 :=
  at149p5l8batch0Ok.2.2.2.2.2.1

theorem at149p5l8a18r65447 : Cell 149 802 5 8 18 false 65447 :=
  at149p5l8batch0Ok.2.2.2.2.2.2.1

theorem at149p5l8m18r65446 : Cell 149 802 5 8 18 true 65446 :=
  at149p5l8batch0Ok.2.2.2.2.2.2.2.1

theorem at149p5l8m18r65454 : Cell 149 802 5 8 18 true 65454 :=
  at149p5l8batch0Ok.2.2.2.2.2.2.2.2.1

theorem at149p5l8m15r3566 : Cell 149 802 5 8 15 true 3566 :=
  at149p5l8batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at149p5l8m18r65445 : Cell 149 802 5 8 18 true 65445 :=
  at149p5l8batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at149p5l8m18r65453 : Cell 149 802 5 8 18 true 65453 :=
  at149p5l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p5l8m18r65447 : Cell 149 802 5 8 18 true 65447 :=
  at149p5l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p5l8m18r65455 : Cell 149 802 5 8 18 true 65455 :=
  at149p5l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p5l8a18r65452 : Cell 149 802 5 8 18 false 65452 :=
  (Cell.halves (i := 5) (l := 8) at149p10l9a18r65452 at149p11l9a18r65452)

theorem at149p5l8a18r65451 : Cell 149 802 5 8 18 false 65451 :=
  (Cell.halves (i := 5) (l := 8) at149p10l9a18r65451 at149p11l9a18r65451)

theorem at149p5l8m18r65448 : Cell 149 802 5 8 18 true 65448 :=
  (Cell.halves (i := 5) (l := 8) at149p10l9m18r65448 at149p11l9m18r65448)

theorem at149p5l8m18r65452 : Cell 149 802 5 8 18 true 65452 :=
  (Cell.halves (i := 5) (l := 8) at149p10l9m18r65452 at149p11l9m18r65452)

theorem at149p5l8m18r65450 : Cell 149 802 5 8 18 true 65450 :=
  (Cell.halves (i := 5) (l := 8) at149p10l9m18r65450 at149p11l9m18r65450)

theorem at149p5l8m18r65449 : Cell 149 802 5 8 18 true 65449 :=
  (Cell.halves (i := 5) (l := 8) at149p10l9m18r65449 at149p11l9m18r65449)

theorem at149p5l8m18r65451 : Cell 149 802 5 8 18 true 65451 :=
  (Cell.halves (i := 5) (l := 8) at149p10l9m18r65451 at149p11l9m18r65451)

end CollatzLocal.Narrow.TwinClaim
end
