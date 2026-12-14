module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAU
public import Level.Count.Angles.PrefixBZ
public import Level.Count.Angles.PrefixCA
public import Level.Count.Angles.PrefixT
public import Level.Count.Angles.PrefixAY
public import Level.Count.Angles.PrefixAZ
public import Level.Count.Angles.PrefixY

/-! # The unmarked estimate at binary skip 181 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at181p12l9batch0 : List Branch :=
  [⟨17, false, 65436, [], 0x0b84⟩,
   ⟨17, false, 65434, [], 0x0c84⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p12l9batch0Ok : proved 181 823 12 9 at181p12l9batch0 := by
  apply History.verify_sound (p := prefix12p9u181) prefix12p9u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at181p12l9a18r65436 : Cell 181 823 12 9 18 false 65436 :=
  at181p12l9batch0Ok.1

theorem at181p12l9a18r65434 : Cell 181 823 12 9 18 false 65434 :=
  at181p12l9batch0Ok.2.1

private def at181p26l10batch0 : List Branch :=
  [⟨17, false, 65436, [], 0x0b85147a0000137a0000⟩,
   ⟨17, false, 65434, [], 0x0b85137a0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p26l10batch0Ok : proved 181 823 26 10 at181p26l10batch0 := by
  apply History.verify_sound (p := prefix26p10u181) prefix26p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at181p26l10a18r65436 : Cell 181 823 26 10 18 false 65436 :=
  at181p26l10batch0Ok.1

theorem at181p26l10a18r65434 : Cell 181 823 26 10 18 false 65434 :=
  at181p26l10batch0Ok.2.1

private def at181p27l10batch0 : List Branch :=
  [⟨17, false, 65436, [], 0x0b84⟩,
   ⟨17, false, 65434, [], 0x0b84⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p27l10batch0Ok : proved 181 823 27 10 at181p27l10batch0 := by
  apply History.verify_sound (p := prefix27p10u181) prefix27p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at181p27l10a18r65436 : Cell 181 823 27 10 18 false 65436 :=
  at181p27l10batch0Ok.1

theorem at181p27l10a18r65434 : Cell 181 823 27 10 18 false 65434 :=
  at181p27l10batch0Ok.2.1

private def at181p6l8batch0 : List Branch :=
  [⟨17, false, 65432, [], 0x0d82⟩,
   ⟨17, false, 65433, [], 0x0e82⟩,
   ⟨17, false, 65435, [], 0x0d82⟩,
   ⟨17, true, 65432, [], 0x0d83⟩,
   ⟨17, true, 65436, [], 0x0d83⟩,
   ⟨17, true, 65434, [], 0x0e83⟩,
   ⟨17, true, 65433, [], 0x0e83⟩,
   ⟨17, true, 65435, [], 0x0e83⟩,
   ⟨17, true, 65431, [], 0x0f81⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p6l8batch0Ok : proved 181 823 6 8 at181p6l8batch0 := by
  apply History.verify_sound (p := prefix6p8u181) prefix6p8u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at181p6l8a18r65432 : Cell 181 823 6 8 18 false 65432 :=
  at181p6l8batch0Ok.1

theorem at181p6l8a18r65433 : Cell 181 823 6 8 18 false 65433 :=
  at181p6l8batch0Ok.2.1

theorem at181p6l8a18r65435 : Cell 181 823 6 8 18 false 65435 :=
  at181p6l8batch0Ok.2.2.1

theorem at181p6l8m18r65432 : Cell 181 823 6 8 18 true 65432 :=
  at181p6l8batch0Ok.2.2.2.1

theorem at181p6l8m18r65436 : Cell 181 823 6 8 18 true 65436 :=
  at181p6l8batch0Ok.2.2.2.2.1

theorem at181p6l8m18r65434 : Cell 181 823 6 8 18 true 65434 :=
  at181p6l8batch0Ok.2.2.2.2.2.1

theorem at181p6l8m18r65433 : Cell 181 823 6 8 18 true 65433 :=
  at181p6l8batch0Ok.2.2.2.2.2.2.1

theorem at181p6l8m18r65435 : Cell 181 823 6 8 18 true 65435 :=
  at181p6l8batch0Ok.2.2.2.2.2.2.2.1

theorem at181p6l8m18r65431 : Cell 181 823 6 8 18 true 65431 :=
  at181p6l8batch0Ok.2.2.2.2.2.2.2.2.1

theorem at181p6l8a18r65436 : Cell 181 823 6 8 18 false 65436 :=
  (Cell.halves (i := 6) (l := 8) at181p12l9a18r65436 (Cell.halves (i := 13) (l := 9) at181p26l10a18r65436 at181p27l10a18r65436))

theorem at181p6l8a18r65434 : Cell 181 823 6 8 18 false 65434 :=
  (Cell.halves (i := 6) (l := 8) at181p12l9a18r65434 (Cell.halves (i := 13) (l := 9) at181p26l10a18r65434 at181p27l10a18r65434))

private def at181p14l9batch0 : List Branch :=
  [⟨17, false, 65433, [], 0x0c83⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p14l9batch0Ok : proved 181 823 14 9 at181p14l9batch0 := by
  apply History.verify_sound (p := prefix14p9u181) prefix14p9u181Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at181p14l9a18r65433 : Cell 181 823 14 9 18 false 65433 :=
  at181p14l9batch0Ok.1

private def at181p15l9batch0 : List Branch :=
  [⟨17, false, 65433, [], 0x0e80⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p15l9batch0Ok : proved 181 823 15 9 at181p15l9batch0 := by
  apply History.verify_sound (p := prefix15p9u181) prefix15p9u181Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at181p15l9a18r65433 : Cell 181 823 15 9 18 false 65433 :=
  at181p15l9batch0Ok.1

private def at181p7l8batch0 : List Branch :=
  [⟨17, false, 65432, [], 0x0c83⟩,
   ⟨17, false, 65436, [], 0x0c83⟩,
   ⟨17, false, 65434, [], 0x0c83⟩,
   ⟨17, false, 65435, [], 0x0c83⟩,
   ⟨17, true, 65432, [], 0x0e82⟩,
   ⟨17, true, 65436, [], 0x0e82⟩,
   ⟨17, true, 65434, [], 0x0e82⟩,
   ⟨17, true, 65433, [], 0x0e82⟩,
   ⟨17, true, 65435, [], 0x0e82⟩,
   ⟨17, true, 65431, [], 0x0c83⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p7l8batch0Ok : proved 181 823 7 8 at181p7l8batch0 := by
  apply History.verify_sound (p := prefix7p8u181) prefix7p8u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at181p7l8a18r65432 : Cell 181 823 7 8 18 false 65432 :=
  at181p7l8batch0Ok.1

theorem at181p7l8a18r65436 : Cell 181 823 7 8 18 false 65436 :=
  at181p7l8batch0Ok.2.1

theorem at181p7l8a18r65434 : Cell 181 823 7 8 18 false 65434 :=
  at181p7l8batch0Ok.2.2.1

theorem at181p7l8a18r65435 : Cell 181 823 7 8 18 false 65435 :=
  at181p7l8batch0Ok.2.2.2.1

theorem at181p7l8m18r65432 : Cell 181 823 7 8 18 true 65432 :=
  at181p7l8batch0Ok.2.2.2.2.1

theorem at181p7l8m18r65436 : Cell 181 823 7 8 18 true 65436 :=
  at181p7l8batch0Ok.2.2.2.2.2.1

theorem at181p7l8m18r65434 : Cell 181 823 7 8 18 true 65434 :=
  at181p7l8batch0Ok.2.2.2.2.2.2.1

theorem at181p7l8m18r65433 : Cell 181 823 7 8 18 true 65433 :=
  at181p7l8batch0Ok.2.2.2.2.2.2.2.1

theorem at181p7l8m18r65435 : Cell 181 823 7 8 18 true 65435 :=
  at181p7l8batch0Ok.2.2.2.2.2.2.2.2.1

theorem at181p7l8m18r65431 : Cell 181 823 7 8 18 true 65431 :=
  at181p7l8batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at181p7l8a18r65433 : Cell 181 823 7 8 18 false 65433 :=
  (Cell.halves (i := 7) (l := 8) at181p14l9a18r65433 at181p15l9a18r65433)

end CollatzLocal.Narrow.TwinClaim
end
