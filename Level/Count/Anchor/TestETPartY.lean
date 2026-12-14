module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixS
public import Level.Count.Angles.PrefixX

/-! # The unmarked estimate at binary skip 149 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at149p6l7batch0 : List Branch :=
  [⟨17, false, 65448, [], 0x0d6a⟩,
   ⟨17, false, 65452, [], 0x0c6e⟩,
   ⟨17, false, 65450, [], 0x0c6e⟩,
   ⟨17, false, 65449, [], 0x0c6c⟩,
   ⟨17, false, 65453, [], 0x0b6e⟩,
   ⟨17, false, 65451, [], 0x0c6d⟩,
   ⟨17, true, 65448, [], 0x0c6e⟩,
   ⟨17, true, 65452, [], 0x0d6e⟩,
   ⟨17, true, 65450, [], 0x0d6d⟩,
   ⟨17, true, 65454, [], 0x0c6d⟩,
   ⟨17, true, 65449, [], 0x0c6e⟩,
   ⟨17, true, 65453, [], 0x0d6d⟩,
   ⟨17, true, 65451, [], 0x0d6e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p6l7batch0Ok : proved 149 802 6 7 at149p6l7batch0 := by
  apply History.verify_sound (p := prefix6p7u149) prefix6p7u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at149p6l7a18r65448 : Cell 149 802 6 7 18 false 65448 :=
  at149p6l7batch0Ok.1

theorem at149p6l7a18r65452 : Cell 149 802 6 7 18 false 65452 :=
  at149p6l7batch0Ok.2.1

theorem at149p6l7a18r65450 : Cell 149 802 6 7 18 false 65450 :=
  at149p6l7batch0Ok.2.2.1

theorem at149p6l7a18r65449 : Cell 149 802 6 7 18 false 65449 :=
  at149p6l7batch0Ok.2.2.2.1

theorem at149p6l7a18r65453 : Cell 149 802 6 7 18 false 65453 :=
  at149p6l7batch0Ok.2.2.2.2.1

theorem at149p6l7a18r65451 : Cell 149 802 6 7 18 false 65451 :=
  at149p6l7batch0Ok.2.2.2.2.2.1

theorem at149p6l7m18r65448 : Cell 149 802 6 7 18 true 65448 :=
  at149p6l7batch0Ok.2.2.2.2.2.2.1

theorem at149p6l7m18r65452 : Cell 149 802 6 7 18 true 65452 :=
  at149p6l7batch0Ok.2.2.2.2.2.2.2.1

theorem at149p6l7m18r65450 : Cell 149 802 6 7 18 true 65450 :=
  at149p6l7batch0Ok.2.2.2.2.2.2.2.2.1

theorem at149p6l7m18r65454 : Cell 149 802 6 7 18 true 65454 :=
  at149p6l7batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at149p6l7m18r65449 : Cell 149 802 6 7 18 true 65449 :=
  at149p6l7batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at149p6l7m18r65453 : Cell 149 802 6 7 18 true 65453 :=
  at149p6l7batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p6l7m18r65451 : Cell 149 802 6 7 18 true 65451 :=
  at149p6l7batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

private def at149p7l7batch0 : List Branch :=
  [⟨17, false, 65448, [], 0x0b6e⟩,
   ⟨17, false, 65452, [], 0x0b6e⟩,
   ⟨17, false, 65450, [], 0x0b6d⟩,
   ⟨17, false, 65449, [], 0x0b6e⟩,
   ⟨17, false, 65453, [], 0x0b6d⟩,
   ⟨17, false, 65451, [], 0x0b6e⟩,
   ⟨17, true, 65448, [], 0x0c6c⟩,
   ⟨17, true, 65452, [], 0x0c6e⟩,
   ⟨17, true, 65450, [], 0x0c6e⟩,
   ⟨17, true, 65454, [], 0x0b6e⟩,
   ⟨17, true, 65449, [], 0x0c6c⟩,
   ⟨17, true, 65453, [], 0x0c6e⟩,
   ⟨17, true, 65451, [], 0x0c6d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p7l7batch0Ok : proved 149 802 7 7 at149p7l7batch0 := by
  apply History.verify_sound (p := prefix7p7u149) prefix7p7u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at149p7l7a18r65448 : Cell 149 802 7 7 18 false 65448 :=
  at149p7l7batch0Ok.1

theorem at149p7l7a18r65452 : Cell 149 802 7 7 18 false 65452 :=
  at149p7l7batch0Ok.2.1

theorem at149p7l7a18r65450 : Cell 149 802 7 7 18 false 65450 :=
  at149p7l7batch0Ok.2.2.1

theorem at149p7l7a18r65449 : Cell 149 802 7 7 18 false 65449 :=
  at149p7l7batch0Ok.2.2.2.1

theorem at149p7l7a18r65453 : Cell 149 802 7 7 18 false 65453 :=
  at149p7l7batch0Ok.2.2.2.2.1

theorem at149p7l7a18r65451 : Cell 149 802 7 7 18 false 65451 :=
  at149p7l7batch0Ok.2.2.2.2.2.1

theorem at149p7l7m18r65448 : Cell 149 802 7 7 18 true 65448 :=
  at149p7l7batch0Ok.2.2.2.2.2.2.1

theorem at149p7l7m18r65452 : Cell 149 802 7 7 18 true 65452 :=
  at149p7l7batch0Ok.2.2.2.2.2.2.2.1

theorem at149p7l7m18r65450 : Cell 149 802 7 7 18 true 65450 :=
  at149p7l7batch0Ok.2.2.2.2.2.2.2.2.1

theorem at149p7l7m18r65454 : Cell 149 802 7 7 18 true 65454 :=
  at149p7l7batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at149p7l7m18r65449 : Cell 149 802 7 7 18 true 65449 :=
  at149p7l7batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at149p7l7m18r65453 : Cell 149 802 7 7 18 true 65453 :=
  at149p7l7batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at149p7l7m18r65451 : Cell 149 802 7 7 18 true 65451 :=
  at149p7l7batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
