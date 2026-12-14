module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixDN
public import Level.Count.Angles.PrefixDZ
public import Level.Count.Angles.PrefixEA
public import Level.Count.Angles.PrefixAV
public import Level.Count.Angles.PrefixS
public import Level.Count.Angles.PrefixX

/-! # The unmarked estimate at binary skip 181 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at181p24l9batch0 : List Branch :=
  [⟨17, true, 65431, [], 0x0b83⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p24l9batch0Ok : proved 181 823 24 9 at181p24l9batch0 := by
  apply History.verify_sound (p := prefix24p9u181) prefix24p9u181Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at181p24l9m18r65431 : Cell 181 823 24 9 18 true 65431 :=
  at181p24l9batch0Ok.1

private def at181p50l10batch0 : List Branch :=
  [⟨17, true, 65431, [], 0x0a85137a0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p50l10batch0Ok : proved 181 823 50 10 at181p50l10batch0 := by
  apply History.verify_sound (p := prefix50p10u181) prefix50p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at181p50l10m18r65431 : Cell 181 823 50 10 18 true 65431 :=
  at181p50l10batch0Ok.1

private def at181p51l10batch0 : List Branch :=
  [⟨17, true, 65431, [], 0x0a84⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p51l10batch0Ok : proved 181 823 51 10 at181p51l10batch0 := by
  apply History.verify_sound (p := prefix51p10u181) prefix51p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at181p51l10m18r65431 : Cell 181 823 51 10 18 true 65431 :=
  at181p51l10batch0Ok.1

private def at181p13l8batch0 : List Branch :=
  [⟨17, true, 65431, [], 0x0b83⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p13l8batch0Ok : proved 181 823 13 8 at181p13l8batch0 := by
  apply History.verify_sound (p := prefix13p8u181) prefix13p8u181Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at181p13l8m18r65431 : Cell 181 823 13 8 18 true 65431 :=
  at181p13l8batch0Ok.1

private def at181p6l7batch0 : List Branch :=
  [⟨17, false, 65432, [], 0x0c82⟩,
   ⟨17, false, 65436, [], 0x0c81⟩,
   ⟨17, false, 65434, [], 0x0d81⟩,
   ⟨17, false, 65433, [], 0x0c81⟩,
   ⟨17, false, 65435, [], 0x0c81⟩,
   ⟨17, true, 65432, [], 0x0c82⟩,
   ⟨17, true, 65436, [], 0x0c82⟩,
   ⟨17, true, 65434, [], 0x0d82⟩,
   ⟨17, true, 65433, [], 0x0d82⟩,
   ⟨17, true, 65437, [], 0x0c82⟩,
   ⟨17, true, 65435, [], 0x0d82⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p6l7batch0Ok : proved 181 823 6 7 at181p6l7batch0 := by
  apply History.verify_sound (p := prefix6p7u181) prefix6p7u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at181p6l7a18r65432 : Cell 181 823 6 7 18 false 65432 :=
  at181p6l7batch0Ok.1

theorem at181p6l7a18r65436 : Cell 181 823 6 7 18 false 65436 :=
  at181p6l7batch0Ok.2.1

theorem at181p6l7a18r65434 : Cell 181 823 6 7 18 false 65434 :=
  at181p6l7batch0Ok.2.2.1

theorem at181p6l7a18r65433 : Cell 181 823 6 7 18 false 65433 :=
  at181p6l7batch0Ok.2.2.2.1

theorem at181p6l7a18r65435 : Cell 181 823 6 7 18 false 65435 :=
  at181p6l7batch0Ok.2.2.2.2.1

theorem at181p6l7m18r65432 : Cell 181 823 6 7 18 true 65432 :=
  at181p6l7batch0Ok.2.2.2.2.2.1

theorem at181p6l7m18r65436 : Cell 181 823 6 7 18 true 65436 :=
  at181p6l7batch0Ok.2.2.2.2.2.2.1

theorem at181p6l7m18r65434 : Cell 181 823 6 7 18 true 65434 :=
  at181p6l7batch0Ok.2.2.2.2.2.2.2.1

theorem at181p6l7m18r65433 : Cell 181 823 6 7 18 true 65433 :=
  at181p6l7batch0Ok.2.2.2.2.2.2.2.2.1

theorem at181p6l7m18r65437 : Cell 181 823 6 7 18 true 65437 :=
  at181p6l7batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at181p6l7m18r65435 : Cell 181 823 6 7 18 true 65435 :=
  at181p6l7batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at181p6l7m18r65431 : Cell 181 823 6 7 18 true 65431 :=
  (Cell.halves (i := 6) (l := 7) (Cell.halves (i := 12) (l := 8) at181p24l9m18r65431 (Cell.halves (i := 25) (l := 9) at181p50l10m18r65431 at181p51l10m18r65431)) at181p13l8m18r65431)

private def at181p7l7batch0 : List Branch :=
  [⟨17, false, 65432, [], 0x0d7f⟩,
   ⟨17, false, 65436, [], 0x0b82⟩,
   ⟨17, false, 65434, [], 0x0b82⟩,
   ⟨17, false, 65433, [], 0x0b82⟩,
   ⟨17, false, 65435, [], 0x0b82⟩,
   ⟨17, true, 65432, [], 0x0c81⟩,
   ⟨17, true, 65436, [], 0x0c82⟩,
   ⟨17, true, 65434, [], 0x0c82⟩,
   ⟨17, true, 65433, [], 0x0d81⟩,
   ⟨17, true, 65437, [], 0x0d80⟩,
   ⟨17, true, 65435, [], 0x0e80⟩,
   ⟨17, true, 65431, [], 0x0b82⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p7l7batch0Ok : proved 181 823 7 7 at181p7l7batch0 := by
  apply History.verify_sound (p := prefix7p7u181) prefix7p7u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at181p7l7a18r65432 : Cell 181 823 7 7 18 false 65432 :=
  at181p7l7batch0Ok.1

theorem at181p7l7a18r65436 : Cell 181 823 7 7 18 false 65436 :=
  at181p7l7batch0Ok.2.1

theorem at181p7l7a18r65434 : Cell 181 823 7 7 18 false 65434 :=
  at181p7l7batch0Ok.2.2.1

theorem at181p7l7a18r65433 : Cell 181 823 7 7 18 false 65433 :=
  at181p7l7batch0Ok.2.2.2.1

theorem at181p7l7a18r65435 : Cell 181 823 7 7 18 false 65435 :=
  at181p7l7batch0Ok.2.2.2.2.1

theorem at181p7l7m18r65432 : Cell 181 823 7 7 18 true 65432 :=
  at181p7l7batch0Ok.2.2.2.2.2.1

theorem at181p7l7m18r65436 : Cell 181 823 7 7 18 true 65436 :=
  at181p7l7batch0Ok.2.2.2.2.2.2.1

theorem at181p7l7m18r65434 : Cell 181 823 7 7 18 true 65434 :=
  at181p7l7batch0Ok.2.2.2.2.2.2.2.1

theorem at181p7l7m18r65433 : Cell 181 823 7 7 18 true 65433 :=
  at181p7l7batch0Ok.2.2.2.2.2.2.2.2.1

theorem at181p7l7m18r65437 : Cell 181 823 7 7 18 true 65437 :=
  at181p7l7batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at181p7l7m18r65435 : Cell 181 823 7 7 18 true 65435 :=
  at181p7l7batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at181p7l7m18r65431 : Cell 181 823 7 7 18 true 65431 :=
  at181p7l7batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
