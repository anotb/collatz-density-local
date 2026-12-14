module

public import Level.Count.Estimate.TwinClaimGroup

/-! # The unmarked estimate at binary skip 77 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at77p12l9batch0 : List Branch :=
  [⟨17, true, 65488, [], 0x42⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at77p12l9batch0Ok : proved 77 644 12 9 at77p12l9batch0 := by
  apply verify_sound (p := (warm 12 9 77)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at77p12l9m18r65488 : Cell 77 644 12 9 18 true 65488 :=
  at77p12l9batch0Ok.1

private def at77p26l10batch0 : List Branch :=
  [⟨17, true, 65488, [], 0x433c004300⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at77p26l10batch0Ok : proved 77 644 26 10 at77p26l10batch0 := by
  apply verify_sound (p := (warm 26 10 77)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at77p26l10m18r65488 : Cell 77 644 26 10 18 true 65488 :=
  at77p26l10batch0Ok.1

private def at77p27l10batch0 : List Branch :=
  [⟨17, true, 65488, [], 0x42⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at77p27l10batch0Ok : proved 77 644 27 10 at77p27l10batch0 := by
  apply verify_sound (p := (warm 27 10 77)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at77p27l10m18r65488 : Cell 77 644 27 10 18 true 65488 :=
  at77p27l10batch0Ok.1

private def at77p6l8batch0 : List Branch :=
  [⟨10, false, 205, [], 0x39⟩,
   ⟨9, true, 136, [], 0x39⟩,
   ⟨8, true, 4, [], 0x39⟩,
   ⟨9, true, 146, [], 0x39⟩,
   ⟨17, true, 65489, [], 0x41⟩,
   ⟨9, true, 9, [], 0x39⟩,
   ⟨9, true, 133, [], 0x39⟩,
   ⟨8, true, 29, [], 0x39⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at77p6l8batch0Ok : proved 77 644 6 8 at77p6l8batch0 := by
  apply verify_sound (p := (warm 6 8 77)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at77p6l8a11r205 : Cell 77 644 6 8 11 false 205 :=
  at77p6l8batch0Ok.1

theorem at77p6l8m10r136 : Cell 77 644 6 8 10 true 136 :=
  at77p6l8batch0Ok.2.1

theorem at77p6l8m9r4 : Cell 77 644 6 8 9 true 4 :=
  at77p6l8batch0Ok.2.2.1

theorem at77p6l8m10r146 : Cell 77 644 6 8 10 true 146 :=
  at77p6l8batch0Ok.2.2.2.1

theorem at77p6l8m18r65489 : Cell 77 644 6 8 18 true 65489 :=
  at77p6l8batch0Ok.2.2.2.2.1

theorem at77p6l8m10r9 : Cell 77 644 6 8 10 true 9 :=
  at77p6l8batch0Ok.2.2.2.2.2.1

theorem at77p6l8m10r133 : Cell 77 644 6 8 10 true 133 :=
  at77p6l8batch0Ok.2.2.2.2.2.2.1

theorem at77p6l8m9r29 : Cell 77 644 6 8 9 true 29 :=
  at77p6l8batch0Ok.2.2.2.2.2.2.2.1

theorem at77p6l8m18r65488 : Cell 77 644 6 8 18 true 65488 :=
  (Cell.halves (i := 6) (l := 8) at77p12l9m18r65488 (Cell.halves (i := 13) (l := 9) at77p26l10m18r65488 at77p27l10m18r65488))

end CollatzLocal.Narrow.TwinClaim
end
