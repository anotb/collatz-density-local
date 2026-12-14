module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBG
public import Level.Count.Angles.PrefixAR

/-! # The unmarked estimate at binary skip 157 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at157p10l10batch0 : List Branch :=
  [⟨17, false, 65448, [], 0x0e75⟩,
   ⟨17, false, 65444, [], 0x0f74⟩,
   ⟨17, false, 65442, [], 0x0d74⟩,
   ⟨17, false, 65446, [], 0x0d7817750000166c0000156c0000146c0000136c0000⟩,
   ⟨17, false, 65449, [], 0x0d75⟩,
   ⟨17, false, 65445, [], 0x0e76136c0000⟩,
   ⟨17, false, 65443, [], 0x0d75⟩,
   ⟨17, false, 65447, [], 0x0e77156c0000146c0000136c0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p10l10batch0Ok : proved 157 802 10 10 at157p10l10batch0 := by
  apply History.verify_sound (p := prefix10p10u157) prefix10p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at157p10l10a18r65448 : Cell 157 802 10 10 18 false 65448 :=
  at157p10l10batch0Ok.1

theorem at157p10l10a18r65444 : Cell 157 802 10 10 18 false 65444 :=
  at157p10l10batch0Ok.2.1

theorem at157p10l10a18r65442 : Cell 157 802 10 10 18 false 65442 :=
  at157p10l10batch0Ok.2.2.1

theorem at157p10l10a18r65446 : Cell 157 802 10 10 18 false 65446 :=
  at157p10l10batch0Ok.2.2.2.1

theorem at157p10l10a18r65449 : Cell 157 802 10 10 18 false 65449 :=
  at157p10l10batch0Ok.2.2.2.2.1

theorem at157p10l10a18r65445 : Cell 157 802 10 10 18 false 65445 :=
  at157p10l10batch0Ok.2.2.2.2.2.1

theorem at157p10l10a18r65443 : Cell 157 802 10 10 18 false 65443 :=
  at157p10l10batch0Ok.2.2.2.2.2.2.1

theorem at157p10l10a18r65447 : Cell 157 802 10 10 18 false 65447 :=
  at157p10l10batch0Ok.2.2.2.2.2.2.2.1

private def at157p10l10batch1 : List Branch :=
  [⟨17, true, 65448, [], 0x0e78166c0000156c0000146c0000136c0000⟩,
   ⟨17, true, 65444, [], 0x0f76136c0000⟩,
   ⟨17, true, 65442, [], 0x0d75⟩,
   ⟨17, true, 65450, [], 0x0e74⟩,
   ⟨17, true, 65446, [], 0x0f7817770000166c0000156c0000146c0000136c0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p10l10batch1Ok : proved 157 802 10 10 at157p10l10batch1 := by
  apply History.verify_sound (p := prefix10p10u157) prefix10p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at157p10l10m18r65448 : Cell 157 802 10 10 18 true 65448 :=
  at157p10l10batch1Ok.1

theorem at157p10l10m18r65444 : Cell 157 802 10 10 18 true 65444 :=
  at157p10l10batch1Ok.2.1

theorem at157p10l10m18r65442 : Cell 157 802 10 10 18 true 65442 :=
  at157p10l10batch1Ok.2.2.1

theorem at157p10l10m18r65450 : Cell 157 802 10 10 18 true 65450 :=
  at157p10l10batch1Ok.2.2.2.1

theorem at157p10l10m18r65446 : Cell 157 802 10 10 18 true 65446 :=
  at157p10l10batch1Ok.2.2.2.2.1

private def at157p10l10batch2 : List Branch :=
  [⟨17, true, 65449, [], 0x0d77156c0000146c0000136c0000⟩,
   ⟨17, true, 65445, [], 0x0e79197700000e7800000e780000167600001577000014750000136c0000⟩,
   ⟨17, true, 65443, [], 0x0e74⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p10l10batch2Ok : proved 157 802 10 10 at157p10l10batch2 := by
  apply History.verify_sound (p := prefix10p10u157) prefix10p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at157p10l10m18r65449 : Cell 157 802 10 10 18 true 65449 :=
  at157p10l10batch2Ok.1

theorem at157p10l10m18r65445 : Cell 157 802 10 10 18 true 65445 :=
  at157p10l10batch2Ok.2.1

theorem at157p10l10m18r65443 : Cell 157 802 10 10 18 true 65443 :=
  at157p10l10batch2Ok.2.2.1

private def at157p10l10batch3 : List Branch :=
  [⟨17, true, 65447, [], 0x0f78176c0000166c0000156c0000146c0000136c0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p10l10batch3Ok : proved 157 802 10 10 at157p10l10batch3 := by
  apply History.verify_sound (p := prefix10p10u157) prefix10p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at157p10l10m18r65447 : Cell 157 802 10 10 18 true 65447 :=
  at157p10l10batch3Ok.1

private def at157p11l10batch0 : List Branch :=
  [⟨17, false, 65448, [], 0x0e75136c0000⟩,
   ⟨17, false, 65444, [], 0x0e75⟩,
   ⟨17, false, 65442, [], 0x0c75⟩,
   ⟨17, false, 65446, [], 0x0e76146c0000136c0000⟩,
   ⟨17, false, 65449, [], 0x0d74⟩,
   ⟨17, false, 65445, [], 0x1075⟩,
   ⟨17, false, 65443, [], 0x0e73⟩,
   ⟨17, false, 65447, [], 0x0e76136c0000⟩,
   ⟨17, true, 65448, [], 0x0e77156c0000146c0000136c0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p11l10batch0Ok : proved 157 802 11 10 at157p11l10batch0 := by
  apply History.verify_sound (p := prefix11p10u157) prefix11p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at157p11l10a18r65448 : Cell 157 802 11 10 18 false 65448 :=
  at157p11l10batch0Ok.1

theorem at157p11l10a18r65444 : Cell 157 802 11 10 18 false 65444 :=
  at157p11l10batch0Ok.2.1

theorem at157p11l10a18r65442 : Cell 157 802 11 10 18 false 65442 :=
  at157p11l10batch0Ok.2.2.1

theorem at157p11l10a18r65446 : Cell 157 802 11 10 18 false 65446 :=
  at157p11l10batch0Ok.2.2.2.1

theorem at157p11l10a18r65449 : Cell 157 802 11 10 18 false 65449 :=
  at157p11l10batch0Ok.2.2.2.2.1

theorem at157p11l10a18r65445 : Cell 157 802 11 10 18 false 65445 :=
  at157p11l10batch0Ok.2.2.2.2.2.1

theorem at157p11l10a18r65443 : Cell 157 802 11 10 18 false 65443 :=
  at157p11l10batch0Ok.2.2.2.2.2.2.1

theorem at157p11l10a18r65447 : Cell 157 802 11 10 18 false 65447 :=
  at157p11l10batch0Ok.2.2.2.2.2.2.2.1

theorem at157p11l10m18r65448 : Cell 157 802 11 10 18 true 65448 :=
  at157p11l10batch0Ok.2.2.2.2.2.2.2.2.1

private def at157p11l10batch1 : List Branch :=
  [⟨17, true, 65444, [], 0x0e7614730000136c0000⟩,
   ⟨17, true, 65442, [], 0x0d74⟩,
   ⟨17, true, 65450, [], 0x0d75⟩,
   ⟨17, true, 65446, [], 0x0e79197700000e7900000e780000166c0000156c0000146c0000136c0000⟩,
   ⟨17, true, 65449, [], 0x0e75⟩,
   ⟨17, true, 65445, [], 0x0f7715760000146c0000136c0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p11l10batch1Ok : proved 157 802 11 10 at157p11l10batch1 := by
  apply History.verify_sound (p := prefix11p10u157) prefix11p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at157p11l10m18r65444 : Cell 157 802 11 10 18 true 65444 :=
  at157p11l10batch1Ok.1

theorem at157p11l10m18r65442 : Cell 157 802 11 10 18 true 65442 :=
  at157p11l10batch1Ok.2.1

theorem at157p11l10m18r65450 : Cell 157 802 11 10 18 true 65450 :=
  at157p11l10batch1Ok.2.2.1

theorem at157p11l10m18r65446 : Cell 157 802 11 10 18 true 65446 :=
  at157p11l10batch1Ok.2.2.2.1

theorem at157p11l10m18r65449 : Cell 157 802 11 10 18 true 65449 :=
  at157p11l10batch1Ok.2.2.2.2.1

theorem at157p11l10m18r65445 : Cell 157 802 11 10 18 true 65445 :=
  at157p11l10batch1Ok.2.2.2.2.2.1

private def at157p11l10batch2 : List Branch :=
  [⟨17, true, 65443, [], 0x0e75⟩,
   ⟨17, true, 65447, [], 0x0e78166c0000156c0000146c0000136c0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p11l10batch2Ok : proved 157 802 11 10 at157p11l10batch2 := by
  apply History.verify_sound (p := prefix11p10u157) prefix11p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at157p11l10m18r65443 : Cell 157 802 11 10 18 true 65443 :=
  at157p11l10batch2Ok.1

theorem at157p11l10m18r65447 : Cell 157 802 11 10 18 true 65447 :=
  at157p11l10batch2Ok.2.1

end CollatzLocal.Narrow.TwinClaim
end
