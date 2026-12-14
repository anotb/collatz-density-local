module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBI
public import Level.Count.Angles.PrefixBK

/-! # The unmarked estimate at binary skip 157 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at157p12l10batch0 : List Branch :=
  [⟨17, false, 65448, [], 0x0e75⟩,
   ⟨17, false, 65444, [], 0x0e74⟩,
   ⟨17, false, 65446, [], 0x0e76136c0000⟩,
   ⟨17, false, 65449, [], 0x0d75⟩,
   ⟨17, false, 65445, [], 0x0e75136c0000⟩,
   ⟨17, false, 65443, [], 0x0d75⟩,
   ⟨17, false, 65447, [], 0x0e76146c0000136c0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p12l10batch0Ok : proved 157 802 12 10 at157p12l10batch0 := by
  apply History.verify_sound (p := prefix12p10u157) prefix12p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at157p12l10a18r65448 : Cell 157 802 12 10 18 false 65448 :=
  at157p12l10batch0Ok.1

theorem at157p12l10a18r65444 : Cell 157 802 12 10 18 false 65444 :=
  at157p12l10batch0Ok.2.1

theorem at157p12l10a18r65446 : Cell 157 802 12 10 18 false 65446 :=
  at157p12l10batch0Ok.2.2.1

theorem at157p12l10a18r65449 : Cell 157 802 12 10 18 false 65449 :=
  at157p12l10batch0Ok.2.2.2.1

theorem at157p12l10a18r65445 : Cell 157 802 12 10 18 false 65445 :=
  at157p12l10batch0Ok.2.2.2.2.1

theorem at157p12l10a18r65443 : Cell 157 802 12 10 18 false 65443 :=
  at157p12l10batch0Ok.2.2.2.2.2.1

theorem at157p12l10a18r65447 : Cell 157 802 12 10 18 false 65447 :=
  at157p12l10batch0Ok.2.2.2.2.2.2.1

private def at157p12l10batch1 : List Branch :=
  [⟨17, true, 65448, [], 0x0c7a196c0000186c0000176c0000166c0000156c0000146c0000136c0000⟩,
   ⟨17, true, 65444, [], 0x0f75⟩,
   ⟨17, true, 65442, [], 0x0d75⟩,
   ⟨17, true, 65450, [], 0x0e72⟩,
   ⟨17, true, 65446, [], 0x0e78166c0000156c0000146c0000136c0000⟩,
   ⟨17, true, 65449, [], 0x0f74⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p12l10batch1Ok : proved 157 802 12 10 at157p12l10batch1 := by
  apply History.verify_sound (p := prefix12p10u157) prefix12p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at157p12l10m18r65448 : Cell 157 802 12 10 18 true 65448 :=
  at157p12l10batch1Ok.1

theorem at157p12l10m18r65444 : Cell 157 802 12 10 18 true 65444 :=
  at157p12l10batch1Ok.2.1

theorem at157p12l10m18r65442 : Cell 157 802 12 10 18 true 65442 :=
  at157p12l10batch1Ok.2.2.1

theorem at157p12l10m18r65450 : Cell 157 802 12 10 18 true 65450 :=
  at157p12l10batch1Ok.2.2.2.1

theorem at157p12l10m18r65446 : Cell 157 802 12 10 18 true 65446 :=
  at157p12l10batch1Ok.2.2.2.2.1

theorem at157p12l10m18r65449 : Cell 157 802 12 10 18 true 65449 :=
  at157p12l10batch1Ok.2.2.2.2.2.1

private def at157p12l10batch2 : List Branch :=
  [⟨17, true, 65445, [], 0x0e78177400000e7700000e770000146c0000136c0000⟩,
   ⟨17, true, 65443, [], 0x0e74⟩,
   ⟨17, true, 65447, [], 0x0e78186c0000176c0000166c0000156c0000146c0000136c0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p12l10batch2Ok : proved 157 802 12 10 at157p12l10batch2 := by
  apply History.verify_sound (p := prefix12p10u157) prefix12p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at157p12l10m18r65445 : Cell 157 802 12 10 18 true 65445 :=
  at157p12l10batch2Ok.1

theorem at157p12l10m18r65443 : Cell 157 802 12 10 18 true 65443 :=
  at157p12l10batch2Ok.2.1

theorem at157p12l10m18r65447 : Cell 157 802 12 10 18 true 65447 :=
  at157p12l10batch2Ok.2.2.1

private def at157p13l10batch0 : List Branch :=
  [⟨17, false, 65448, [], 0x0e75⟩,
   ⟨17, false, 65444, [], 0x0d75⟩,
   ⟨17, false, 65446, [], 0x0d77156c0000146c0000136c0000⟩,
   ⟨17, false, 65449, [], 0x0d74⟩,
   ⟨17, false, 65445, [], 0x0e75⟩,
   ⟨17, false, 65443, [], 0x0d74⟩,
   ⟨17, false, 65447, [], 0x0c78166c0000156c0000146c0000136c0000⟩,
   ⟨17, true, 65448, [], 0x0e76146c0000136c0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p13l10batch0Ok : proved 157 802 13 10 at157p13l10batch0 := by
  apply History.verify_sound (p := prefix13p10u157) prefix13p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at157p13l10a18r65448 : Cell 157 802 13 10 18 false 65448 :=
  at157p13l10batch0Ok.1

theorem at157p13l10a18r65444 : Cell 157 802 13 10 18 false 65444 :=
  at157p13l10batch0Ok.2.1

theorem at157p13l10a18r65446 : Cell 157 802 13 10 18 false 65446 :=
  at157p13l10batch0Ok.2.2.1

theorem at157p13l10a18r65449 : Cell 157 802 13 10 18 false 65449 :=
  at157p13l10batch0Ok.2.2.2.1

theorem at157p13l10a18r65445 : Cell 157 802 13 10 18 false 65445 :=
  at157p13l10batch0Ok.2.2.2.2.1

theorem at157p13l10a18r65443 : Cell 157 802 13 10 18 false 65443 :=
  at157p13l10batch0Ok.2.2.2.2.2.1

theorem at157p13l10a18r65447 : Cell 157 802 13 10 18 false 65447 :=
  at157p13l10batch0Ok.2.2.2.2.2.2.1

theorem at157p13l10m18r65448 : Cell 157 802 13 10 18 true 65448 :=
  at157p13l10batch0Ok.2.2.2.2.2.2.2.1

private def at157p13l10batch1 : List Branch :=
  [⟨17, true, 65444, [], 0x0e76136c0000⟩,
   ⟨17, true, 65442, [], 0x0d73⟩,
   ⟨17, true, 65450, [], 0x0d75⟩,
   ⟨17, true, 65446, [], 0x0e7817750000166c0000156c0000146c0000136c0000⟩,
   ⟨17, true, 65449, [], 0x0e75⟩,
   ⟨17, true, 65445, [], 0x0f76146c0000136c0000⟩,
   ⟨17, true, 65443, [], 0x0d75⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p13l10batch1Ok : proved 157 802 13 10 at157p13l10batch1 := by
  apply History.verify_sound (p := prefix13p10u157) prefix13p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at157p13l10m18r65444 : Cell 157 802 13 10 18 true 65444 :=
  at157p13l10batch1Ok.1

theorem at157p13l10m18r65442 : Cell 157 802 13 10 18 true 65442 :=
  at157p13l10batch1Ok.2.1

theorem at157p13l10m18r65450 : Cell 157 802 13 10 18 true 65450 :=
  at157p13l10batch1Ok.2.2.1

theorem at157p13l10m18r65446 : Cell 157 802 13 10 18 true 65446 :=
  at157p13l10batch1Ok.2.2.2.1

theorem at157p13l10m18r65449 : Cell 157 802 13 10 18 true 65449 :=
  at157p13l10batch1Ok.2.2.2.2.1

theorem at157p13l10m18r65445 : Cell 157 802 13 10 18 true 65445 :=
  at157p13l10batch1Ok.2.2.2.2.2.1

theorem at157p13l10m18r65443 : Cell 157 802 13 10 18 true 65443 :=
  at157p13l10batch1Ok.2.2.2.2.2.2.1

private def at157p13l10batch2 : List Branch :=
  [⟨17, true, 65447, [], 0x0f77166c0000156c0000146c0000136c0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p13l10batch2Ok : proved 157 802 13 10 at157p13l10batch2 := by
  apply History.verify_sound (p := prefix13p10u157) prefix13p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at157p13l10m18r65447 : Cell 157 802 13 10 18 true 65447 :=
  at157p13l10batch2Ok.1

end CollatzLocal.Narrow.TwinClaim
end
