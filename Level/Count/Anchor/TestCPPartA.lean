module

public import Level.Count.Estimate.TwinClaimGroup

/-! # The unmarked estimate at binary skip 93 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at93p0l12batch0 : List Branch :=
  [⟨27, false, 67108807, [], 0x54⟩,
   ⟨27, true, 67108807, [], 0x53⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at93p0l12batch0Ok : proved 93 644 0 12 at93p0l12batch0 := by
  apply verify_sound (p := (warm 0 12 93)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at93p0l12a28r67108807 : Cell 93 644 0 12 28 false 67108807 :=
  at93p0l12batch0Ok.1

theorem at93p0l12m28r67108807 : Cell 93 644 0 12 28 true 67108807 :=
  at93p0l12batch0Ok.2.1

private def at93p1l12batch0 : List Branch :=
  [⟨27, false, 67108807, [], 0x54⟩,
   ⟨27, true, 67108807, [], 0x54⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at93p1l12batch0Ok : proved 93 644 1 12 at93p1l12batch0 := by
  apply verify_sound (p := (warm 1 12 93)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at93p1l12a28r67108807 : Cell 93 644 1 12 28 false 67108807 :=
  at93p1l12batch0Ok.1

theorem at93p1l12m28r67108807 : Cell 93 644 1 12 28 true 67108807 :=
  at93p1l12batch0Ok.2.1

end CollatzLocal.Narrow.TwinClaim
end
