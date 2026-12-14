module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixDH
public import Level.Count.Angles.PrefixDI
public import Level.Count.Angles.PrefixDJ
public import Level.Count.Angles.PrefixDG
public import Level.Count.Angles.PrefixAM
public import Level.Count.Angles.PrefixDS
public import Level.Count.Angles.PrefixDT
public import Level.Count.Angles.PrefixCJ
public import Level.Count.Angles.PrefixCK
public import Level.Count.Angles.PrefixAP

/-! # The unmarked estimate at binary skip 165 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at165p40l10batch0 : List Branch :=
  [⟨17, true, 65443, [], 0x0d7a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p40l10batch0Ok : proved 165 802 40 10 at165p40l10batch0 := by
  apply History.verify_sound (p := prefix40p10u165) prefix40p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at165p40l10m18r65443 : Cell 165 802 40 10 18 true 65443 :=
  at165p40l10batch0Ok.1

private def at165p41l10batch0 : List Branch :=
  [⟨17, true, 65443, [], 0x0e78⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p41l10batch0Ok : proved 165 802 41 10 at165p41l10batch0 := by
  apply History.verify_sound (p := prefix41p10u165) prefix41p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at165p41l10m18r65443 : Cell 165 802 41 10 18 true 65443 :=
  at165p41l10batch0Ok.1

private def at165p20l9batch0 : List Branch :=
  [⟨17, true, 65442, [], 0x0e79⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p20l9batch0Ok : proved 165 802 20 9 at165p20l9batch0 := by
  apply History.verify_sound (p := prefix20p9u165) prefix20p9u165Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at165p20l9m18r65442 : Cell 165 802 20 9 18 true 65442 :=
  at165p20l9batch0Ok.1

theorem at165p20l9m18r65443 : Cell 165 802 20 9 18 true 65443 :=
  (Cell.halves (i := 20) (l := 9) at165p40l10m18r65443 at165p41l10m18r65443)

private def at165p21l9batch0 : List Branch :=
  [⟨17, true, 65442, [], 0x0e79⟩,
   ⟨17, true, 65443, [], 0x0e79⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p21l9batch0Ok : proved 165 802 21 9 at165p21l9batch0 := by
  apply History.verify_sound (p := prefix21p9u165) prefix21p9u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at165p21l9m18r65442 : Cell 165 802 21 9 18 true 65442 :=
  at165p21l9batch0Ok.1

theorem at165p21l9m18r65443 : Cell 165 802 21 9 18 true 65443 :=
  at165p21l9batch0Ok.2.1

private def at165p10l8batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0d78⟩,
   ⟨17, false, 65444, [], 0x0d79⟩,
   ⟨17, false, 65442, [], 0x0d79⟩,
   ⟨17, false, 65441, [], 0x0d79⟩,
   ⟨17, false, 65443, [], 0x0e78⟩,
   ⟨17, true, 65440, [], 0x0e78⟩,
   ⟨17, true, 65444, [], 0x0f79⟩,
   ⟨17, true, 65441, [], 0x0e79⟩,
   ⟨17, true, 65445, [], 0x0e78⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p10l8batch0Ok : proved 165 802 10 8 at165p10l8batch0 := by
  apply History.verify_sound (p := prefix10p8u165) prefix10p8u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at165p10l8a18r65440 : Cell 165 802 10 8 18 false 65440 :=
  at165p10l8batch0Ok.1

theorem at165p10l8a18r65444 : Cell 165 802 10 8 18 false 65444 :=
  at165p10l8batch0Ok.2.1

theorem at165p10l8a18r65442 : Cell 165 802 10 8 18 false 65442 :=
  at165p10l8batch0Ok.2.2.1

theorem at165p10l8a18r65441 : Cell 165 802 10 8 18 false 65441 :=
  at165p10l8batch0Ok.2.2.2.1

theorem at165p10l8a18r65443 : Cell 165 802 10 8 18 false 65443 :=
  at165p10l8batch0Ok.2.2.2.2.1

theorem at165p10l8m18r65440 : Cell 165 802 10 8 18 true 65440 :=
  at165p10l8batch0Ok.2.2.2.2.2.1

theorem at165p10l8m18r65444 : Cell 165 802 10 8 18 true 65444 :=
  at165p10l8batch0Ok.2.2.2.2.2.2.1

theorem at165p10l8m18r65441 : Cell 165 802 10 8 18 true 65441 :=
  at165p10l8batch0Ok.2.2.2.2.2.2.2.1

theorem at165p10l8m18r65445 : Cell 165 802 10 8 18 true 65445 :=
  at165p10l8batch0Ok.2.2.2.2.2.2.2.2.1

theorem at165p10l8m18r65442 : Cell 165 802 10 8 18 true 65442 :=
  (Cell.halves (i := 10) (l := 8) at165p20l9m18r65442 at165p21l9m18r65442)

theorem at165p10l8m18r65443 : Cell 165 802 10 8 18 true 65443 :=
  (Cell.halves (i := 10) (l := 8) at165p20l9m18r65443 at165p21l9m18r65443)

private def at165p44l10batch0 : List Branch :=
  [⟨17, true, 65441, [], 0x0c7a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p44l10batch0Ok : proved 165 802 44 10 at165p44l10batch0 := by
  apply History.verify_sound (p := prefix44p10u165) prefix44p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at165p44l10m18r65441 : Cell 165 802 44 10 18 true 65441 :=
  at165p44l10batch0Ok.1

private def at165p45l10batch0 : List Branch :=
  [⟨17, true, 65441, [], 0x0c7b13700000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p45l10batch0Ok : proved 165 802 45 10 at165p45l10batch0 := by
  apply History.verify_sound (p := prefix45p10u165) prefix45p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at165p45l10m18r65441 : Cell 165 802 45 10 18 true 65441 :=
  at165p45l10batch0Ok.1

private def at165p22l9batch0 : List Branch :=
  [⟨17, true, 65442, [], 0x0d7a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p22l9batch0Ok : proved 165 802 22 9 at165p22l9batch0 := by
  apply History.verify_sound (p := prefix22p9u165) prefix22p9u165Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at165p22l9m18r65442 : Cell 165 802 22 9 18 true 65442 :=
  at165p22l9batch0Ok.1

theorem at165p22l9m18r65441 : Cell 165 802 22 9 18 true 65441 :=
  (Cell.halves (i := 22) (l := 9) at165p44l10m18r65441 at165p45l10m18r65441)

private def at165p23l9batch0 : List Branch :=
  [⟨17, true, 65442, [], 0x0e78⟩,
   ⟨17, true, 65441, [], 0x0c7a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p23l9batch0Ok : proved 165 802 23 9 at165p23l9batch0 := by
  apply History.verify_sound (p := prefix23p9u165) prefix23p9u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at165p23l9m18r65442 : Cell 165 802 23 9 18 true 65442 :=
  at165p23l9batch0Ok.1

theorem at165p23l9m18r65441 : Cell 165 802 23 9 18 true 65441 :=
  at165p23l9batch0Ok.2.1

private def at165p11l8batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0d76⟩,
   ⟨17, false, 65444, [], 0x0d77⟩,
   ⟨17, false, 65442, [], 0x0d78⟩,
   ⟨17, false, 65441, [], 0x0d78⟩,
   ⟨17, false, 65443, [], 0x0d79⟩,
   ⟨17, true, 65440, [], 0x0d79⟩,
   ⟨17, true, 65444, [], 0x0f78⟩,
   ⟨17, true, 65445, [], 0x0d79⟩,
   ⟨17, true, 65443, [], 0x0e79⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p11l8batch0Ok : proved 165 802 11 8 at165p11l8batch0 := by
  apply History.verify_sound (p := prefix11p8u165) prefix11p8u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at165p11l8a18r65440 : Cell 165 802 11 8 18 false 65440 :=
  at165p11l8batch0Ok.1

theorem at165p11l8a18r65444 : Cell 165 802 11 8 18 false 65444 :=
  at165p11l8batch0Ok.2.1

theorem at165p11l8a18r65442 : Cell 165 802 11 8 18 false 65442 :=
  at165p11l8batch0Ok.2.2.1

theorem at165p11l8a18r65441 : Cell 165 802 11 8 18 false 65441 :=
  at165p11l8batch0Ok.2.2.2.1

theorem at165p11l8a18r65443 : Cell 165 802 11 8 18 false 65443 :=
  at165p11l8batch0Ok.2.2.2.2.1

theorem at165p11l8m18r65440 : Cell 165 802 11 8 18 true 65440 :=
  at165p11l8batch0Ok.2.2.2.2.2.1

theorem at165p11l8m18r65444 : Cell 165 802 11 8 18 true 65444 :=
  at165p11l8batch0Ok.2.2.2.2.2.2.1

theorem at165p11l8m18r65445 : Cell 165 802 11 8 18 true 65445 :=
  at165p11l8batch0Ok.2.2.2.2.2.2.2.1

theorem at165p11l8m18r65443 : Cell 165 802 11 8 18 true 65443 :=
  at165p11l8batch0Ok.2.2.2.2.2.2.2.2.1

theorem at165p11l8m18r65442 : Cell 165 802 11 8 18 true 65442 :=
  (Cell.halves (i := 11) (l := 8) at165p22l9m18r65442 at165p23l9m18r65442)

theorem at165p11l8m18r65441 : Cell 165 802 11 8 18 true 65441 :=
  (Cell.halves (i := 11) (l := 8) at165p22l9m18r65441 at165p23l9m18r65441)

end CollatzLocal.Narrow.TwinClaim
end
