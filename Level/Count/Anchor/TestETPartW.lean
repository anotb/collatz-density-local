module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixDH
public import Level.Count.Angles.PrefixDI
public import Level.Count.Angles.PrefixDG
public import Level.Count.Angles.PrefixAM
public import Level.Count.Angles.PrefixAP

/-! # The unmarked estimate at binary skip 149 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at149p40l10batch0 : List Branch :=
  [⟨17, true, 65451, [], 0x0b70⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p40l10batch0Ok : proved 149 802 40 10 at149p40l10batch0 := by
  apply History.verify_sound (p := prefix40p10u149) prefix40p10u149Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at149p40l10m18r65451 : Cell 149 802 40 10 18 true 65451 :=
  at149p40l10batch0Ok.1

private def at149p41l10batch0 : List Branch :=
  [⟨17, true, 65451, [], 0x0b7013660000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p41l10batch0Ok : proved 149 802 41 10 at149p41l10batch0 := by
  apply History.verify_sound (p := prefix41p10u149) prefix41p10u149Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at149p41l10m18r65451 : Cell 149 802 41 10 18 true 65451 :=
  at149p41l10batch0Ok.1

private def at149p21l9batch0 : List Branch :=
  [⟨17, true, 65451, [], 0x0c6f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p21l9batch0Ok : proved 149 802 21 9 at149p21l9batch0 := by
  apply History.verify_sound (p := prefix21p9u149) prefix21p9u149Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at149p21l9m18r65451 : Cell 149 802 21 9 18 true 65451 :=
  at149p21l9batch0Ok.1

private def at149p10l8batch0 : List Branch :=
  [⟨17, false, 65452, [], 0x0c6e⟩,
   ⟨17, true, 65452, [], 0x0d6e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p10l8batch0Ok : proved 149 802 10 8 at149p10l8batch0 := by
  apply History.verify_sound (p := prefix10p8u149) prefix10p8u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at149p10l8a18r65452 : Cell 149 802 10 8 18 false 65452 :=
  at149p10l8batch0Ok.1

theorem at149p10l8m18r65452 : Cell 149 802 10 8 18 true 65452 :=
  at149p10l8batch0Ok.2.1

theorem at149p10l8m18r65451 : Cell 149 802 10 8 18 true 65451 :=
  (Cell.halves (i := 10) (l := 8) (Cell.halves (i := 20) (l := 9) at149p40l10m18r65451 at149p41l10m18r65451) at149p21l9m18r65451)

private def at149p11l8batch0 : List Branch :=
  [⟨17, false, 65452, [], 0x0c6b⟩,
   ⟨17, true, 65452, [], 0x0d6d⟩,
   ⟨17, true, 65451, [], 0x0c6e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at149p11l8batch0Ok : proved 149 802 11 8 at149p11l8batch0 := by
  apply History.verify_sound (p := prefix11p8u149) prefix11p8u149Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at149p11l8a18r65452 : Cell 149 802 11 8 18 false 65452 :=
  at149p11l8batch0Ok.1

theorem at149p11l8m18r65452 : Cell 149 802 11 8 18 true 65452 :=
  at149p11l8batch0Ok.2.1

theorem at149p11l8m18r65451 : Cell 149 802 11 8 18 true 65451 :=
  at149p11l8batch0Ok.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
