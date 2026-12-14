module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAU
public import Level.Count.Angles.PrefixAW
public import Level.Count.Angles.PrefixT
public import Level.Count.Angles.PrefixAY
public import Level.Count.Angles.PrefixAZ
public import Level.Count.Angles.PrefixY

/-! # The unmarked estimate at binary skip 149 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at149p12l9batch0 : List Branch :=
  [⟨17, true, 65450, [], 0x0d6f⟩,
   ⟨17, true, 65451, [], 0x0e6f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p12l9batch0Ok : proved 149 802 12 9 at149p12l9batch0 := by
  apply History.verify_sound (p := prefix12p9u149) prefix12p9u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at149p12l9m18r65450 : Cell 149 802 12 9 18 true 65450 :=
  at149p12l9batch0Ok.1

theorem at149p12l9m18r65451 : Cell 149 802 12 9 18 true 65451 :=
  at149p12l9batch0Ok.2.1

private def at149p13l9batch0 : List Branch :=
  [⟨17, true, 65450, [], 0x0e6e⟩,
   ⟨17, true, 65451, [], 0x0d6f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p13l9batch0Ok : proved 149 802 13 9 at149p13l9batch0 := by
  apply History.verify_sound (p := prefix13p9u149) prefix13p9u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at149p13l9m18r65450 : Cell 149 802 13 9 18 true 65450 :=
  at149p13l9batch0Ok.1

theorem at149p13l9m18r65451 : Cell 149 802 13 9 18 true 65451 :=
  at149p13l9batch0Ok.2.1

private def at149p6l8batch0 : List Branch :=
  [⟨17, false, 65452, [], 0x0e6d⟩,
   ⟨17, false, 65450, [], 0x0f6d⟩,
   ⟨17, false, 65449, [], 0x0d6e⟩,
   ⟨17, false, 65453, [], 0x0e6c⟩,
   ⟨17, false, 65451, [], 0x0d6f⟩,
   ⟨17, true, 65448, [], 0x0d6e⟩,
   ⟨17, true, 65452, [], 0x0f6f⟩,
   ⟨17, true, 65454, [], 0x0d6f⟩,
   ⟨17, true, 65449, [], 0x0e6f⟩,
   ⟨17, true, 65453, [], 0x0e6e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p6l8batch0Ok : proved 149 802 6 8 at149p6l8batch0 := by
  apply History.verify_sound (p := prefix6p8u149) prefix6p8u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at149p6l8a18r65452 : Cell 149 802 6 8 18 false 65452 :=
  at149p6l8batch0Ok.1

theorem at149p6l8a18r65450 : Cell 149 802 6 8 18 false 65450 :=
  at149p6l8batch0Ok.2.1

theorem at149p6l8a18r65449 : Cell 149 802 6 8 18 false 65449 :=
  at149p6l8batch0Ok.2.2.1

theorem at149p6l8a18r65453 : Cell 149 802 6 8 18 false 65453 :=
  at149p6l8batch0Ok.2.2.2.1

theorem at149p6l8a18r65451 : Cell 149 802 6 8 18 false 65451 :=
  at149p6l8batch0Ok.2.2.2.2.1

theorem at149p6l8m18r65448 : Cell 149 802 6 8 18 true 65448 :=
  at149p6l8batch0Ok.2.2.2.2.2.1

theorem at149p6l8m18r65452 : Cell 149 802 6 8 18 true 65452 :=
  at149p6l8batch0Ok.2.2.2.2.2.2.1

theorem at149p6l8m18r65454 : Cell 149 802 6 8 18 true 65454 :=
  at149p6l8batch0Ok.2.2.2.2.2.2.2.1

theorem at149p6l8m18r65449 : Cell 149 802 6 8 18 true 65449 :=
  at149p6l8batch0Ok.2.2.2.2.2.2.2.2.1

theorem at149p6l8m18r65453 : Cell 149 802 6 8 18 true 65453 :=
  at149p6l8batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at149p6l8m18r65450 : Cell 149 802 6 8 18 true 65450 :=
  (Cell.halves (i := 6) (l := 8) at149p12l9m18r65450 at149p13l9m18r65450)

theorem at149p6l8m18r65451 : Cell 149 802 6 8 18 true 65451 :=
  (Cell.halves (i := 6) (l := 8) at149p12l9m18r65451 at149p13l9m18r65451)

private def at149p14l9batch0 : List Branch :=
  [⟨17, true, 65452, [], 0x0e6d⟩,
   ⟨17, true, 65453, [], 0x0c6f⟩,
   ⟨17, true, 65451, [], 0x0e6e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p14l9batch0Ok : proved 149 802 14 9 at149p14l9batch0 := by
  apply History.verify_sound (p := prefix14p9u149) prefix14p9u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at149p14l9m18r65452 : Cell 149 802 14 9 18 true 65452 :=
  at149p14l9batch0Ok.1

theorem at149p14l9m18r65453 : Cell 149 802 14 9 18 true 65453 :=
  at149p14l9batch0Ok.2.1

theorem at149p14l9m18r65451 : Cell 149 802 14 9 18 true 65451 :=
  at149p14l9batch0Ok.2.2.1

private def at149p15l9batch0 : List Branch :=
  [⟨17, true, 65452, [], 0x0c6f⟩,
   ⟨17, true, 65453, [], 0x0e6b⟩,
   ⟨17, true, 65451, [], 0x0d6f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p15l9batch0Ok : proved 149 802 15 9 at149p15l9batch0 := by
  apply History.verify_sound (p := prefix15p9u149) prefix15p9u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at149p15l9m18r65452 : Cell 149 802 15 9 18 true 65452 :=
  at149p15l9batch0Ok.1

theorem at149p15l9m18r65453 : Cell 149 802 15 9 18 true 65453 :=
  at149p15l9batch0Ok.2.1

theorem at149p15l9m18r65451 : Cell 149 802 15 9 18 true 65451 :=
  at149p15l9batch0Ok.2.2.1

private def at149p7l8batch0 : List Branch :=
  [⟨17, false, 65452, [], 0x0c6f⟩,
   ⟨17, false, 65450, [], 0x0d6e⟩,
   ⟨17, false, 65449, [], 0x0c6f⟩,
   ⟨17, false, 65453, [], 0x0c6f⟩,
   ⟨17, false, 65451, [], 0x0d6e⟩,
   ⟨17, true, 65448, [], 0x0c6f⟩,
   ⟨17, true, 65450, [], 0x0e6f⟩,
   ⟨17, true, 65454, [], 0x0d6e⟩,
   ⟨17, true, 65449, [], 0x0e6e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p7l8batch0Ok : proved 149 802 7 8 at149p7l8batch0 := by
  apply History.verify_sound (p := prefix7p8u149) prefix7p8u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at149p7l8a18r65452 : Cell 149 802 7 8 18 false 65452 :=
  at149p7l8batch0Ok.1

theorem at149p7l8a18r65450 : Cell 149 802 7 8 18 false 65450 :=
  at149p7l8batch0Ok.2.1

theorem at149p7l8a18r65449 : Cell 149 802 7 8 18 false 65449 :=
  at149p7l8batch0Ok.2.2.1

theorem at149p7l8a18r65453 : Cell 149 802 7 8 18 false 65453 :=
  at149p7l8batch0Ok.2.2.2.1

theorem at149p7l8a18r65451 : Cell 149 802 7 8 18 false 65451 :=
  at149p7l8batch0Ok.2.2.2.2.1

theorem at149p7l8m18r65448 : Cell 149 802 7 8 18 true 65448 :=
  at149p7l8batch0Ok.2.2.2.2.2.1

theorem at149p7l8m18r65450 : Cell 149 802 7 8 18 true 65450 :=
  at149p7l8batch0Ok.2.2.2.2.2.2.1

theorem at149p7l8m18r65454 : Cell 149 802 7 8 18 true 65454 :=
  at149p7l8batch0Ok.2.2.2.2.2.2.2.1

theorem at149p7l8m18r65449 : Cell 149 802 7 8 18 true 65449 :=
  at149p7l8batch0Ok.2.2.2.2.2.2.2.2.1

theorem at149p7l8m18r65452 : Cell 149 802 7 8 18 true 65452 :=
  (Cell.halves (i := 7) (l := 8) at149p14l9m18r65452 at149p15l9m18r65452)

theorem at149p7l8m18r65453 : Cell 149 802 7 8 18 true 65453 :=
  (Cell.halves (i := 7) (l := 8) at149p14l9m18r65453 at149p15l9m18r65453)

theorem at149p7l8m18r65451 : Cell 149 802 7 8 18 true 65451 :=
  (Cell.halves (i := 7) (l := 8) at149p14l9m18r65451 at149p15l9m18r65451)

end CollatzLocal.Narrow.TwinClaim
end
