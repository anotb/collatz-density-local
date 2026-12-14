module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAF
public import Level.Count.Angles.PrefixAJ
public import Level.Count.Angles.PrefixBG
public import Level.Count.Angles.PrefixAR

/-! # The unmarked estimate at binary skip 149 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at149p8l10batch0 : List Branch :=
  [⟨17, false, 65448, [], 0x0e6f⟩,
   ⟨17, false, 65452, [], 0x0d711467000013670000⟩,
   ⟨17, false, 65450, [], 0x0e70⟩,
   ⟨17, false, 65449, [], 0x0e7013670000⟩,
   ⟨17, false, 65453, [], 0x0c70⟩,
   ⟨17, false, 65451, [], 0x0e70⟩,
   ⟨17, false, 65447, [], 0x0c70⟩,
   ⟨17, true, 65448, [], 0x0e70⟩,
   ⟨17, true, 65444, [], 0x0b70⟩,
   ⟨17, true, 65452, [], 0x0e711467000013670000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p8l10batch0Ok : proved 149 802 8 10 at149p8l10batch0 := by
  apply History.verify_sound (p := prefix8p10u149) prefix8p10u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at149p8l10a18r65448 : Cell 149 802 8 10 18 false 65448 :=
  at149p8l10batch0Ok.1

theorem at149p8l10a18r65452 : Cell 149 802 8 10 18 false 65452 :=
  at149p8l10batch0Ok.2.1

theorem at149p8l10a18r65450 : Cell 149 802 8 10 18 false 65450 :=
  at149p8l10batch0Ok.2.2.1

theorem at149p8l10a18r65449 : Cell 149 802 8 10 18 false 65449 :=
  at149p8l10batch0Ok.2.2.2.1

theorem at149p8l10a18r65453 : Cell 149 802 8 10 18 false 65453 :=
  at149p8l10batch0Ok.2.2.2.2.1

theorem at149p8l10a18r65451 : Cell 149 802 8 10 18 false 65451 :=
  at149p8l10batch0Ok.2.2.2.2.2.1

theorem at149p8l10a18r65447 : Cell 149 802 8 10 18 false 65447 :=
  at149p8l10batch0Ok.2.2.2.2.2.2.1

theorem at149p8l10m18r65448 : Cell 149 802 8 10 18 true 65448 :=
  at149p8l10batch0Ok.2.2.2.2.2.2.2.1

theorem at149p8l10m18r65444 : Cell 149 802 8 10 18 true 65444 :=
  at149p8l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at149p8l10m18r65452 : Cell 149 802 8 10 18 true 65452 :=
  at149p8l10batch0Ok.2.2.2.2.2.2.2.2.2.1

private def at149p8l10batch1 : List Branch :=
  [⟨17, true, 65450, [], 0x0e72157000001467000013670000⟩,
   ⟨17, true, 65454, [], 0x0d6f⟩,
   ⟨17, true, 65449, [], 0x0e7114700000136f0000⟩,
   ⟨17, true, 65453, [], 0x0e70⟩,
   ⟨17, true, 65451, [], 0x0d74187100000d73000016670000156700001467000013670000⟩,
   ⟨17, true, 65447, [], 0x0e6f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p8l10batch1Ok : proved 149 802 8 10 at149p8l10batch1 := by
  apply History.verify_sound (p := prefix8p10u149) prefix8p10u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at149p8l10m18r65450 : Cell 149 802 8 10 18 true 65450 :=
  at149p8l10batch1Ok.1

theorem at149p8l10m18r65454 : Cell 149 802 8 10 18 true 65454 :=
  at149p8l10batch1Ok.2.1

theorem at149p8l10m18r65449 : Cell 149 802 8 10 18 true 65449 :=
  at149p8l10batch1Ok.2.2.1

theorem at149p8l10m18r65453 : Cell 149 802 8 10 18 true 65453 :=
  at149p8l10batch1Ok.2.2.2.1

theorem at149p8l10m18r65451 : Cell 149 802 8 10 18 true 65451 :=
  at149p8l10batch1Ok.2.2.2.2.1

theorem at149p8l10m18r65447 : Cell 149 802 8 10 18 true 65447 :=
  at149p8l10batch1Ok.2.2.2.2.2.1

private def at149p9l10batch0 : List Branch :=
  [⟨17, false, 65448, [], 0x0d70⟩,
   ⟨17, false, 65452, [], 0x0d70⟩,
   ⟨17, false, 65450, [], 0x0d711467000013670000⟩,
   ⟨17, false, 65449, [], 0x0d70⟩,
   ⟨17, false, 65453, [], 0x0d6f⟩,
   ⟨17, false, 65451, [], 0x0e7013670000⟩,
   ⟨17, false, 65447, [], 0x0c6f⟩,
   ⟨17, true, 65448, [], 0x0e6f⟩,
   ⟨17, true, 65444, [], 0x0b6f⟩,
   ⟨17, true, 65452, [], 0x0f70⟩,
   ⟨17, true, 65450, [], 0x0f7113670000⟩,
   ⟨17, true, 65454, [], 0x0c70⟩,
   ⟨17, true, 65449, [], 0x0f70⟩,
   ⟨17, true, 65453, [], 0x0e6f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p9l10batch0Ok : proved 149 802 9 10 at149p9l10batch0 := by
  apply History.verify_sound (p := prefix9p10u149) prefix9p10u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at149p9l10a18r65448 : Cell 149 802 9 10 18 false 65448 :=
  at149p9l10batch0Ok.1

theorem at149p9l10a18r65452 : Cell 149 802 9 10 18 false 65452 :=
  at149p9l10batch0Ok.2.1

theorem at149p9l10a18r65450 : Cell 149 802 9 10 18 false 65450 :=
  at149p9l10batch0Ok.2.2.1

theorem at149p9l10a18r65449 : Cell 149 802 9 10 18 false 65449 :=
  at149p9l10batch0Ok.2.2.2.1

theorem at149p9l10a18r65453 : Cell 149 802 9 10 18 false 65453 :=
  at149p9l10batch0Ok.2.2.2.2.1

theorem at149p9l10a18r65451 : Cell 149 802 9 10 18 false 65451 :=
  at149p9l10batch0Ok.2.2.2.2.2.1

theorem at149p9l10a18r65447 : Cell 149 802 9 10 18 false 65447 :=
  at149p9l10batch0Ok.2.2.2.2.2.2.1

theorem at149p9l10m18r65448 : Cell 149 802 9 10 18 true 65448 :=
  at149p9l10batch0Ok.2.2.2.2.2.2.2.1

theorem at149p9l10m18r65444 : Cell 149 802 9 10 18 true 65444 :=
  at149p9l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at149p9l10m18r65452 : Cell 149 802 9 10 18 true 65452 :=
  at149p9l10batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at149p9l10m18r65450 : Cell 149 802 9 10 18 true 65450 :=
  at149p9l10batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at149p9l10m18r65454 : Cell 149 802 9 10 18 true 65454 :=
  at149p9l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p9l10m18r65449 : Cell 149 802 9 10 18 true 65449 :=
  at149p9l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p9l10m18r65453 : Cell 149 802 9 10 18 true 65453 :=
  at149p9l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private def at149p9l10batch1 : List Branch :=
  [⟨17, true, 65451, [], 0x0e72156700001467000013670000⟩,
   ⟨17, true, 65447, [], 0x0d70⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p9l10batch1Ok : proved 149 802 9 10 at149p9l10batch1 := by
  apply History.verify_sound (p := prefix9p10u149) prefix9p10u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at149p9l10m18r65451 : Cell 149 802 9 10 18 true 65451 :=
  at149p9l10batch1Ok.1

theorem at149p9l10m18r65447 : Cell 149 802 9 10 18 true 65447 :=
  at149p9l10batch1Ok.2.1

private def at149p10l10batch0 : List Branch :=
  [⟨17, false, 65448, [], 0x0c70⟩,
   ⟨17, false, 65452, [], 0x0d6f⟩,
   ⟨17, false, 65450, [], 0x0d70⟩,
   ⟨17, false, 65449, [], 0x0e6f⟩,
   ⟨17, false, 65453, [], 0x0c70⟩,
   ⟨17, false, 65451, [], 0x0d70⟩,
   ⟨17, false, 65447, [], 0x0c70⟩,
   ⟨17, true, 65448, [], 0x0e70⟩,
   ⟨17, true, 65444, [], 0x0b70⟩,
   ⟨17, true, 65452, [], 0x0e7013670000⟩,
   ⟨17, true, 65450, [], 0x0e711467000013670000⟩,
   ⟨17, true, 65454, [], 0x0d6e⟩,
   ⟨17, true, 65449, [], 0x0e71146e000013670000⟩,
   ⟨17, true, 65453, [], 0x0d70⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p10l10batch0Ok : proved 149 802 10 10 at149p10l10batch0 := by
  apply History.verify_sound (p := prefix10p10u149) prefix10p10u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at149p10l10a18r65448 : Cell 149 802 10 10 18 false 65448 :=
  at149p10l10batch0Ok.1

theorem at149p10l10a18r65452 : Cell 149 802 10 10 18 false 65452 :=
  at149p10l10batch0Ok.2.1

theorem at149p10l10a18r65450 : Cell 149 802 10 10 18 false 65450 :=
  at149p10l10batch0Ok.2.2.1

theorem at149p10l10a18r65449 : Cell 149 802 10 10 18 false 65449 :=
  at149p10l10batch0Ok.2.2.2.1

theorem at149p10l10a18r65453 : Cell 149 802 10 10 18 false 65453 :=
  at149p10l10batch0Ok.2.2.2.2.1

theorem at149p10l10a18r65451 : Cell 149 802 10 10 18 false 65451 :=
  at149p10l10batch0Ok.2.2.2.2.2.1

theorem at149p10l10a18r65447 : Cell 149 802 10 10 18 false 65447 :=
  at149p10l10batch0Ok.2.2.2.2.2.2.1

theorem at149p10l10m18r65448 : Cell 149 802 10 10 18 true 65448 :=
  at149p10l10batch0Ok.2.2.2.2.2.2.2.1

theorem at149p10l10m18r65444 : Cell 149 802 10 10 18 true 65444 :=
  at149p10l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at149p10l10m18r65452 : Cell 149 802 10 10 18 true 65452 :=
  at149p10l10batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at149p10l10m18r65450 : Cell 149 802 10 10 18 true 65450 :=
  at149p10l10batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at149p10l10m18r65454 : Cell 149 802 10 10 18 true 65454 :=
  at149p10l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p10l10m18r65449 : Cell 149 802 10 10 18 true 65449 :=
  at149p10l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p10l10m18r65453 : Cell 149 802 10 10 18 true 65453 :=
  at149p10l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private def at149p10l10batch1 : List Branch :=
  [⟨17, true, 65451, [], 0x0e7113670000⟩,
   ⟨17, true, 65447, [], 0x0d6f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p10l10batch1Ok : proved 149 802 10 10 at149p10l10batch1 := by
  apply History.verify_sound (p := prefix10p10u149) prefix10p10u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at149p10l10m18r65451 : Cell 149 802 10 10 18 true 65451 :=
  at149p10l10batch1Ok.1

theorem at149p10l10m18r65447 : Cell 149 802 10 10 18 true 65447 :=
  at149p10l10batch1Ok.2.1

private def at149p11l10batch0 : List Branch :=
  [⟨17, false, 65448, [], 0x0d6e⟩,
   ⟨17, false, 65452, [], 0x0d70⟩,
   ⟨17, false, 65450, [], 0x0d7113670000⟩,
   ⟨17, false, 65449, [], 0x0d70⟩,
   ⟨17, false, 65453, [], 0x0c6f⟩,
   ⟨17, false, 65451, [], 0x0e6f⟩,
   ⟨17, false, 65447, [], 0x0c70⟩,
   ⟨17, true, 65448, [], 0x0d70⟩,
   ⟨17, true, 65444, [], 0x0c6c⟩,
   ⟨17, true, 65452, [], 0x0e70⟩,
   ⟨17, true, 65450, [], 0x0d73176f00000d720000156700001467000013670000⟩,
   ⟨17, true, 65454, [], 0x0c70⟩,
   ⟨17, true, 65449, [], 0x0e70⟩,
   ⟨17, true, 65453, [], 0x116d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p11l10batch0Ok : proved 149 802 11 10 at149p11l10batch0 := by
  apply History.verify_sound (p := prefix11p10u149) prefix11p10u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at149p11l10a18r65448 : Cell 149 802 11 10 18 false 65448 :=
  at149p11l10batch0Ok.1

theorem at149p11l10a18r65452 : Cell 149 802 11 10 18 false 65452 :=
  at149p11l10batch0Ok.2.1

theorem at149p11l10a18r65450 : Cell 149 802 11 10 18 false 65450 :=
  at149p11l10batch0Ok.2.2.1

theorem at149p11l10a18r65449 : Cell 149 802 11 10 18 false 65449 :=
  at149p11l10batch0Ok.2.2.2.1

theorem at149p11l10a18r65453 : Cell 149 802 11 10 18 false 65453 :=
  at149p11l10batch0Ok.2.2.2.2.1

theorem at149p11l10a18r65451 : Cell 149 802 11 10 18 false 65451 :=
  at149p11l10batch0Ok.2.2.2.2.2.1

theorem at149p11l10a18r65447 : Cell 149 802 11 10 18 false 65447 :=
  at149p11l10batch0Ok.2.2.2.2.2.2.1

theorem at149p11l10m18r65448 : Cell 149 802 11 10 18 true 65448 :=
  at149p11l10batch0Ok.2.2.2.2.2.2.2.1

theorem at149p11l10m18r65444 : Cell 149 802 11 10 18 true 65444 :=
  at149p11l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at149p11l10m18r65452 : Cell 149 802 11 10 18 true 65452 :=
  at149p11l10batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at149p11l10m18r65450 : Cell 149 802 11 10 18 true 65450 :=
  at149p11l10batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at149p11l10m18r65454 : Cell 149 802 11 10 18 true 65454 :=
  at149p11l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p11l10m18r65449 : Cell 149 802 11 10 18 true 65449 :=
  at149p11l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p11l10m18r65453 : Cell 149 802 11 10 18 true 65453 :=
  at149p11l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private def at149p11l10batch1 : List Branch :=
  [⟨17, true, 65451, [], 0x0e711467000013670000⟩,
   ⟨17, true, 65447, [], 0x0c70⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p11l10batch1Ok : proved 149 802 11 10 at149p11l10batch1 := by
  apply History.verify_sound (p := prefix11p10u149) prefix11p10u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at149p11l10m18r65451 : Cell 149 802 11 10 18 true 65451 :=
  at149p11l10batch1Ok.1

theorem at149p11l10m18r65447 : Cell 149 802 11 10 18 true 65447 :=
  at149p11l10batch1Ok.2.1

end CollatzLocal.Narrow.TwinClaim
end
