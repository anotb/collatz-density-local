module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAD
public import Level.Count.Angles.PrefixAH

/-! # The unmarked estimate at binary skip 149 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at149p8l8batch0 : List Branch :=
  [⟨17, false, 65451, [], 0x0d6d⟩,
   ⟨17, true, 65452, [], 0x0e6e⟩,
   ⟨17, true, 65450, [], 0x0e6d⟩,
   ⟨17, true, 65454, [], 0x0d6c⟩,
   ⟨17, true, 65449, [], 0x0c6f⟩,
   ⟨17, true, 65453, [], 0x0d6f⟩,
   ⟨17, true, 65451, [], 0x0e6e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p8l8batch0Ok : proved 149 802 8 8 at149p8l8batch0 := by
  apply History.verify_sound (p := prefix8p8u149) prefix8p8u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at149p8l8a18r65451 : Cell 149 802 8 8 18 false 65451 :=
  at149p8l8batch0Ok.1

theorem at149p8l8m18r65452 : Cell 149 802 8 8 18 true 65452 :=
  at149p8l8batch0Ok.2.1

theorem at149p8l8m18r65450 : Cell 149 802 8 8 18 true 65450 :=
  at149p8l8batch0Ok.2.2.1

theorem at149p8l8m18r65454 : Cell 149 802 8 8 18 true 65454 :=
  at149p8l8batch0Ok.2.2.2.1

theorem at149p8l8m18r65449 : Cell 149 802 8 8 18 true 65449 :=
  at149p8l8batch0Ok.2.2.2.2.1

theorem at149p8l8m18r65453 : Cell 149 802 8 8 18 true 65453 :=
  at149p8l8batch0Ok.2.2.2.2.2.1

theorem at149p8l8m18r65451 : Cell 149 802 8 8 18 true 65451 :=
  at149p8l8batch0Ok.2.2.2.2.2.2.1

private def at149p9l8batch0 : List Branch :=
  [⟨17, false, 65451, [], 0x0c6f⟩,
   ⟨17, true, 65452, [], 0x0d6f⟩,
   ⟨17, true, 65450, [], 0x0d6e⟩,
   ⟨17, true, 65454, [], 0x0c6f⟩,
   ⟨17, true, 65449, [], 0x0c6e⟩,
   ⟨17, true, 65453, [], 0x0d6e⟩,
   ⟨17, true, 65451, [], 0x0d6f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p9l8batch0Ok : proved 149 802 9 8 at149p9l8batch0 := by
  apply History.verify_sound (p := prefix9p8u149) prefix9p8u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at149p9l8a18r65451 : Cell 149 802 9 8 18 false 65451 :=
  at149p9l8batch0Ok.1

theorem at149p9l8m18r65452 : Cell 149 802 9 8 18 true 65452 :=
  at149p9l8batch0Ok.2.1

theorem at149p9l8m18r65450 : Cell 149 802 9 8 18 true 65450 :=
  at149p9l8batch0Ok.2.2.1

theorem at149p9l8m18r65454 : Cell 149 802 9 8 18 true 65454 :=
  at149p9l8batch0Ok.2.2.2.1

theorem at149p9l8m18r65449 : Cell 149 802 9 8 18 true 65449 :=
  at149p9l8batch0Ok.2.2.2.2.1

theorem at149p9l8m18r65453 : Cell 149 802 9 8 18 true 65453 :=
  at149p9l8batch0Ok.2.2.2.2.2.1

theorem at149p9l8m18r65451 : Cell 149 802 9 8 18 true 65451 :=
  at149p9l8batch0Ok.2.2.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
