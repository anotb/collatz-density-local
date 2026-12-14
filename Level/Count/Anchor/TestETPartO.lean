module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBI
public import Level.Count.Angles.PrefixBK
public import Level.Count.Angles.PrefixU
public import Level.Count.Angles.PrefixBL
public import Level.Count.Angles.PrefixBN
public import Level.Count.Angles.PrefixZ

/-! # The unmarked estimate at binary skip 149 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at149p12l10batch0 : List Branch :=
  [⟨17, false, 65450, [], 0x0d70⟩,
   ⟨17, false, 65451, [], 0x0d70⟩,
   ⟨17, true, 65452, [], 0x0f6f⟩,
   ⟨17, true, 65450, [], 0x0f70⟩,
   ⟨17, true, 65449, [], 0x0f6f⟩,
   ⟨17, true, 65451, [], 0x0f70⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p12l10batch0Ok : proved 149 802 12 10 at149p12l10batch0 := by
  apply History.verify_sound (p := prefix12p10u149) prefix12p10u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at149p12l10a18r65450 : Cell 149 802 12 10 18 false 65450 :=
  at149p12l10batch0Ok.1

theorem at149p12l10a18r65451 : Cell 149 802 12 10 18 false 65451 :=
  at149p12l10batch0Ok.2.1

theorem at149p12l10m18r65452 : Cell 149 802 12 10 18 true 65452 :=
  at149p12l10batch0Ok.2.2.1

theorem at149p12l10m18r65450 : Cell 149 802 12 10 18 true 65450 :=
  at149p12l10batch0Ok.2.2.2.1

theorem at149p12l10m18r65449 : Cell 149 802 12 10 18 true 65449 :=
  at149p12l10batch0Ok.2.2.2.2.1

theorem at149p12l10m18r65451 : Cell 149 802 12 10 18 true 65451 :=
  at149p12l10batch0Ok.2.2.2.2.2.1

private def at149p13l10batch0 : List Branch :=
  [⟨17, false, 65450, [], 0x0d6f⟩,
   ⟨17, false, 65451, [], 0x0d6f⟩,
   ⟨17, true, 65452, [], 0x0e70⟩,
   ⟨17, true, 65450, [], 0x0e7013670000⟩,
   ⟨17, true, 65449, [], 0x0e70⟩,
   ⟨17, true, 65451, [], 0x0e711467000013670000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p13l10batch0Ok : proved 149 802 13 10 at149p13l10batch0 := by
  apply History.verify_sound (p := prefix13p10u149) prefix13p10u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at149p13l10a18r65450 : Cell 149 802 13 10 18 false 65450 :=
  at149p13l10batch0Ok.1

theorem at149p13l10a18r65451 : Cell 149 802 13 10 18 false 65451 :=
  at149p13l10batch0Ok.2.1

theorem at149p13l10m18r65452 : Cell 149 802 13 10 18 true 65452 :=
  at149p13l10batch0Ok.2.2.1

theorem at149p13l10m18r65450 : Cell 149 802 13 10 18 true 65450 :=
  at149p13l10batch0Ok.2.2.2.1

theorem at149p13l10m18r65449 : Cell 149 802 13 10 18 true 65449 :=
  at149p13l10batch0Ok.2.2.2.2.1

theorem at149p13l10m18r65451 : Cell 149 802 13 10 18 true 65451 :=
  at149p13l10batch0Ok.2.2.2.2.2.1

private def at149p6l9batch0 : List Branch :=
  [⟨17, false, 65448, [], 0x0d6f⟩,
   ⟨17, false, 65452, [], 0x0e6f⟩,
   ⟨17, false, 65449, [], 0x0e6f⟩,
   ⟨17, false, 65453, [], 0x0d6e⟩,
   ⟨17, true, 65448, [], 0x0e6f⟩,
   ⟨17, true, 65446, [], 0x0e6d⟩,
   ⟨17, true, 65453, [], 0x0e6f⟩,
   ⟨17, true, 65447, [], 0x0e6e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p6l9batch0Ok : proved 149 802 6 9 at149p6l9batch0 := by
  apply History.verify_sound (p := prefix6p9u149) prefix6p9u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at149p6l9a18r65448 : Cell 149 802 6 9 18 false 65448 :=
  at149p6l9batch0Ok.1

theorem at149p6l9a18r65452 : Cell 149 802 6 9 18 false 65452 :=
  at149p6l9batch0Ok.2.1

theorem at149p6l9a18r65449 : Cell 149 802 6 9 18 false 65449 :=
  at149p6l9batch0Ok.2.2.1

theorem at149p6l9a18r65453 : Cell 149 802 6 9 18 false 65453 :=
  at149p6l9batch0Ok.2.2.2.1

theorem at149p6l9m18r65448 : Cell 149 802 6 9 18 true 65448 :=
  at149p6l9batch0Ok.2.2.2.2.1

theorem at149p6l9m18r65446 : Cell 149 802 6 9 18 true 65446 :=
  at149p6l9batch0Ok.2.2.2.2.2.1

theorem at149p6l9m18r65453 : Cell 149 802 6 9 18 true 65453 :=
  at149p6l9batch0Ok.2.2.2.2.2.2.1

theorem at149p6l9m18r65447 : Cell 149 802 6 9 18 true 65447 :=
  at149p6l9batch0Ok.2.2.2.2.2.2.2.1

theorem at149p6l9a18r65450 : Cell 149 802 6 9 18 false 65450 :=
  (Cell.halves (i := 6) (l := 9) at149p12l10a18r65450 at149p13l10a18r65450)

theorem at149p6l9a18r65451 : Cell 149 802 6 9 18 false 65451 :=
  (Cell.halves (i := 6) (l := 9) at149p12l10a18r65451 at149p13l10a18r65451)

theorem at149p6l9m18r65452 : Cell 149 802 6 9 18 true 65452 :=
  (Cell.halves (i := 6) (l := 9) at149p12l10m18r65452 at149p13l10m18r65452)

theorem at149p6l9m18r65450 : Cell 149 802 6 9 18 true 65450 :=
  (Cell.halves (i := 6) (l := 9) at149p12l10m18r65450 at149p13l10m18r65450)

theorem at149p6l9m18r65449 : Cell 149 802 6 9 18 true 65449 :=
  (Cell.halves (i := 6) (l := 9) at149p12l10m18r65449 at149p13l10m18r65449)

theorem at149p6l9m18r65451 : Cell 149 802 6 9 18 true 65451 :=
  (Cell.halves (i := 6) (l := 9) at149p12l10m18r65451 at149p13l10m18r65451)

private def at149p14l10batch0 : List Branch :=
  [⟨17, false, 65449, [], 0x0e6d⟩,
   ⟨17, false, 65451, [], 0x0d70⟩,
   ⟨17, true, 65452, [], 0x0e6f⟩,
   ⟨17, true, 65450, [], 0x0e70⟩,
   ⟨17, true, 65449, [], 0x0d70⟩,
   ⟨17, true, 65451, [], 0x0e70⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p14l10batch0Ok : proved 149 802 14 10 at149p14l10batch0 := by
  apply History.verify_sound (p := prefix14p10u149) prefix14p10u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at149p14l10a18r65449 : Cell 149 802 14 10 18 false 65449 :=
  at149p14l10batch0Ok.1

theorem at149p14l10a18r65451 : Cell 149 802 14 10 18 false 65451 :=
  at149p14l10batch0Ok.2.1

theorem at149p14l10m18r65452 : Cell 149 802 14 10 18 true 65452 :=
  at149p14l10batch0Ok.2.2.1

theorem at149p14l10m18r65450 : Cell 149 802 14 10 18 true 65450 :=
  at149p14l10batch0Ok.2.2.2.1

theorem at149p14l10m18r65449 : Cell 149 802 14 10 18 true 65449 :=
  at149p14l10batch0Ok.2.2.2.2.1

theorem at149p14l10m18r65451 : Cell 149 802 14 10 18 true 65451 :=
  at149p14l10batch0Ok.2.2.2.2.2.1

private def at149p15l10batch0 : List Branch :=
  [⟨17, false, 65449, [], 0x0c70⟩,
   ⟨17, false, 65451, [], 0x0c7316670000156700001467000013670000⟩,
   ⟨17, true, 65452, [], 0x0e70⟩,
   ⟨17, true, 65450, [], 0x0f6f⟩,
   ⟨17, true, 65449, [], 0x0e6f⟩,
   ⟨17, true, 65451, [], 0x0e7013670000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p15l10batch0Ok : proved 149 802 15 10 at149p15l10batch0 := by
  apply History.verify_sound (p := prefix15p10u149) prefix15p10u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at149p15l10a18r65449 : Cell 149 802 15 10 18 false 65449 :=
  at149p15l10batch0Ok.1

theorem at149p15l10a18r65451 : Cell 149 802 15 10 18 false 65451 :=
  at149p15l10batch0Ok.2.1

theorem at149p15l10m18r65452 : Cell 149 802 15 10 18 true 65452 :=
  at149p15l10batch0Ok.2.2.1

theorem at149p15l10m18r65450 : Cell 149 802 15 10 18 true 65450 :=
  at149p15l10batch0Ok.2.2.2.1

theorem at149p15l10m18r65449 : Cell 149 802 15 10 18 true 65449 :=
  at149p15l10batch0Ok.2.2.2.2.1

theorem at149p15l10m18r65451 : Cell 149 802 15 10 18 true 65451 :=
  at149p15l10batch0Ok.2.2.2.2.2.1

private def at149p7l9batch0 : List Branch :=
  [⟨17, false, 65448, [], 0x0d6f⟩,
   ⟨17, false, 65452, [], 0x0e6e⟩,
   ⟨17, false, 65450, [], 0x0e6f⟩,
   ⟨17, false, 65453, [], 0x0d6f⟩,
   ⟨17, true, 65448, [], 0x0e6e⟩,
   ⟨17, true, 65446, [], 0x0c6f⟩,
   ⟨17, true, 65453, [], 0x0e6f⟩,
   ⟨17, true, 65447, [], 0x0d6f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p7l9batch0Ok : proved 149 802 7 9 at149p7l9batch0 := by
  apply History.verify_sound (p := prefix7p9u149) prefix7p9u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at149p7l9a18r65448 : Cell 149 802 7 9 18 false 65448 :=
  at149p7l9batch0Ok.1

theorem at149p7l9a18r65452 : Cell 149 802 7 9 18 false 65452 :=
  at149p7l9batch0Ok.2.1

theorem at149p7l9a18r65450 : Cell 149 802 7 9 18 false 65450 :=
  at149p7l9batch0Ok.2.2.1

theorem at149p7l9a18r65453 : Cell 149 802 7 9 18 false 65453 :=
  at149p7l9batch0Ok.2.2.2.1

theorem at149p7l9m18r65448 : Cell 149 802 7 9 18 true 65448 :=
  at149p7l9batch0Ok.2.2.2.2.1

theorem at149p7l9m18r65446 : Cell 149 802 7 9 18 true 65446 :=
  at149p7l9batch0Ok.2.2.2.2.2.1

theorem at149p7l9m18r65453 : Cell 149 802 7 9 18 true 65453 :=
  at149p7l9batch0Ok.2.2.2.2.2.2.1

theorem at149p7l9m18r65447 : Cell 149 802 7 9 18 true 65447 :=
  at149p7l9batch0Ok.2.2.2.2.2.2.2.1

theorem at149p7l9a18r65449 : Cell 149 802 7 9 18 false 65449 :=
  (Cell.halves (i := 7) (l := 9) at149p14l10a18r65449 at149p15l10a18r65449)

theorem at149p7l9a18r65451 : Cell 149 802 7 9 18 false 65451 :=
  (Cell.halves (i := 7) (l := 9) at149p14l10a18r65451 at149p15l10a18r65451)

theorem at149p7l9m18r65452 : Cell 149 802 7 9 18 true 65452 :=
  (Cell.halves (i := 7) (l := 9) at149p14l10m18r65452 at149p15l10m18r65452)

theorem at149p7l9m18r65450 : Cell 149 802 7 9 18 true 65450 :=
  (Cell.halves (i := 7) (l := 9) at149p14l10m18r65450 at149p15l10m18r65450)

theorem at149p7l9m18r65449 : Cell 149 802 7 9 18 true 65449 :=
  (Cell.halves (i := 7) (l := 9) at149p14l10m18r65449 at149p15l10m18r65449)

theorem at149p7l9m18r65451 : Cell 149 802 7 9 18 true 65451 :=
  (Cell.halves (i := 7) (l := 9) at149p14l10m18r65451 at149p15l10m18r65451)

end CollatzLocal.Narrow.TwinClaim
end
