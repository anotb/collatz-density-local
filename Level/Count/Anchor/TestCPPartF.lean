module

public import Level.Count.Estimate.TwinClaimGroup

/-! # The unmarked estimate at binary skip 93 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at93p4l10batch0 : List Branch :=
  [⟨17, false, 65480, [], 0x4c⟩,
   ⟨17, false, 65479, [], 0x4a⟩,
   ⟨17, true, 65480, [], 0x4c⟩,
   ⟨17, true, 65478, [], 0x4c⟩,
   ⟨17, true, 65481, [], 0x4b⟩,
   ⟨17, true, 65477, [], 0x4d⟩,
   ⟨17, true, 16835, [], 0x44⟩,
   ⟨17, true, 65479, [], 0x4d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at93p4l10batch0Ok : proved 93 644 4 10 at93p4l10batch0 := by
  apply verify_sound (p := (warm 4 10 93)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at93p4l10a18r65480 : Cell 93 644 4 10 18 false 65480 :=
  at93p4l10batch0Ok.1

theorem at93p4l10a18r65479 : Cell 93 644 4 10 18 false 65479 :=
  at93p4l10batch0Ok.2.1

theorem at93p4l10m18r65480 : Cell 93 644 4 10 18 true 65480 :=
  at93p4l10batch0Ok.2.2.1

theorem at93p4l10m18r65478 : Cell 93 644 4 10 18 true 65478 :=
  at93p4l10batch0Ok.2.2.2.1

theorem at93p4l10m18r65481 : Cell 93 644 4 10 18 true 65481 :=
  at93p4l10batch0Ok.2.2.2.2.1

theorem at93p4l10m18r65477 : Cell 93 644 4 10 18 true 65477 :=
  at93p4l10batch0Ok.2.2.2.2.2.1

theorem at93p4l10m18r16835 : Cell 93 644 4 10 18 true 16835 :=
  at93p4l10batch0Ok.2.2.2.2.2.2.1

theorem at93p4l10m18r65479 : Cell 93 644 4 10 18 true 65479 :=
  at93p4l10batch0Ok.2.2.2.2.2.2.2.1

private def at93p5l10batch0 : List Branch :=
  [⟨17, false, 65480, [], 0x4b⟩,
   ⟨17, false, 65479, [], 0x4d⟩,
   ⟨17, true, 65480, [], 0x4c⟩,
   ⟨17, true, 65478, [], 0x4c⟩,
   ⟨17, true, 65481, [], 0x4c⟩,
   ⟨17, true, 65477, [], 0x4b⟩,
   ⟨17, true, 16835, [], 0x44⟩,
   ⟨17, true, 65479, [], 0x4c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at93p5l10batch0Ok : proved 93 644 5 10 at93p5l10batch0 := by
  apply verify_sound (p := (warm 5 10 93)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at93p5l10a18r65480 : Cell 93 644 5 10 18 false 65480 :=
  at93p5l10batch0Ok.1

theorem at93p5l10a18r65479 : Cell 93 644 5 10 18 false 65479 :=
  at93p5l10batch0Ok.2.1

theorem at93p5l10m18r65480 : Cell 93 644 5 10 18 true 65480 :=
  at93p5l10batch0Ok.2.2.1

theorem at93p5l10m18r65478 : Cell 93 644 5 10 18 true 65478 :=
  at93p5l10batch0Ok.2.2.2.1

theorem at93p5l10m18r65481 : Cell 93 644 5 10 18 true 65481 :=
  at93p5l10batch0Ok.2.2.2.2.1

theorem at93p5l10m18r65477 : Cell 93 644 5 10 18 true 65477 :=
  at93p5l10batch0Ok.2.2.2.2.2.1

theorem at93p5l10m18r16835 : Cell 93 644 5 10 18 true 16835 :=
  at93p5l10batch0Ok.2.2.2.2.2.2.1

theorem at93p5l10m18r65479 : Cell 93 644 5 10 18 true 65479 :=
  at93p5l10batch0Ok.2.2.2.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
