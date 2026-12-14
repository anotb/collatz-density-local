module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixDJ
public import Level.Count.Angles.PrefixAM
public import Level.Count.Angles.PrefixAP

/-! # The unmarked estimate at binary skip 157 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at157p20l9batch0 : List Branch :=
  [⟨17, true, 65446, [], 0x0c74⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p20l9batch0Ok : proved 157 802 20 9 at157p20l9batch0 := by
  apply History.verify_sound (p := prefix20p9u157) prefix20p9u157Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at157p20l9m18r65446 : Cell 157 802 20 9 18 true 65446 :=
  at157p20l9batch0Ok.1

private def at157p42l10batch0 : List Branch :=
  [⟨17, true, 65446, [], 0x0c75⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p42l10batch0Ok : proved 157 802 42 10 at157p42l10batch0 := by
  apply History.verify_sound (p := (warm 42 10 157)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at157p42l10m18r65446 : Cell 157 802 42 10 18 true 65446 :=
  at157p42l10batch0Ok.1

private def at157p43l10batch0 : List Branch :=
  [⟨17, true, 65446, [], 0x0b76136b0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p43l10batch0Ok : proved 157 802 43 10 at157p43l10batch0 := by
  apply History.verify_sound (p := (warm 43 10 157)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at157p43l10m18r65446 : Cell 157 802 43 10 18 true 65446 :=
  at157p43l10batch0Ok.1

private def at157p10l8batch0 : List Branch :=
  [⟨17, false, 65448, [], 0x0c73⟩,
   ⟨17, false, 65445, [], 0x0c74⟩,
   ⟨17, true, 65448, [], 0x0d74⟩,
   ⟨17, true, 65449, [], 0x0d73⟩,
   ⟨17, true, 65447, [], 0x0e73⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p10l8batch0Ok : proved 157 802 10 8 at157p10l8batch0 := by
  apply History.verify_sound (p := prefix10p8u157) prefix10p8u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at157p10l8a18r65448 : Cell 157 802 10 8 18 false 65448 :=
  at157p10l8batch0Ok.1

theorem at157p10l8a18r65445 : Cell 157 802 10 8 18 false 65445 :=
  at157p10l8batch0Ok.2.1

theorem at157p10l8m18r65448 : Cell 157 802 10 8 18 true 65448 :=
  at157p10l8batch0Ok.2.2.1

theorem at157p10l8m18r65449 : Cell 157 802 10 8 18 true 65449 :=
  at157p10l8batch0Ok.2.2.2.1

theorem at157p10l8m18r65447 : Cell 157 802 10 8 18 true 65447 :=
  at157p10l8batch0Ok.2.2.2.2.1

theorem at157p10l8m18r65446 : Cell 157 802 10 8 18 true 65446 :=
  (Cell.halves (i := 10) (l := 8) at157p20l9m18r65446 (Cell.halves (i := 21) (l := 9) at157p42l10m18r65446 at157p43l10m18r65446))

private def at157p11l8batch0 : List Branch :=
  [⟨17, false, 65448, [], 0x0c72⟩,
   ⟨17, false, 65445, [], 0x0c71⟩,
   ⟨17, true, 65448, [], 0x0d73⟩,
   ⟨17, true, 65446, [], 0x0d74⟩,
   ⟨17, true, 65449, [], 0x0c74⟩,
   ⟨17, true, 65447, [], 0x0d74⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p11l8batch0Ok : proved 157 802 11 8 at157p11l8batch0 := by
  apply History.verify_sound (p := prefix11p8u157) prefix11p8u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at157p11l8a18r65448 : Cell 157 802 11 8 18 false 65448 :=
  at157p11l8batch0Ok.1

theorem at157p11l8a18r65445 : Cell 157 802 11 8 18 false 65445 :=
  at157p11l8batch0Ok.2.1

theorem at157p11l8m18r65448 : Cell 157 802 11 8 18 true 65448 :=
  at157p11l8batch0Ok.2.2.1

theorem at157p11l8m18r65446 : Cell 157 802 11 8 18 true 65446 :=
  at157p11l8batch0Ok.2.2.2.1

theorem at157p11l8m18r65449 : Cell 157 802 11 8 18 true 65449 :=
  at157p11l8batch0Ok.2.2.2.2.1

theorem at157p11l8m18r65447 : Cell 157 802 11 8 18 true 65447 :=
  at157p11l8batch0Ok.2.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
