module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixDN
public import Level.Count.Angles.PrefixDZ
public import Level.Count.Angles.PrefixEA
public import Level.Count.Angles.PrefixAT
public import Level.Count.Angles.PrefixAV
public import Level.Count.Angles.PrefixS
public import Level.Count.Angles.PrefixDL
public import Level.Count.Angles.PrefixDM
public import Level.Count.Angles.PrefixX

/-! # The unmarked estimate at binary skip 205 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at205p24l9batch0 : List Branch :=
  [⟨17, true, 65421, [], 0x0092⟩,
   ⟨17, true, 65423, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p24l9batch0Ok : proved 205 823 24 9 at205p24l9batch0 := by
  apply History.verify_sound (p := prefix24p9u205) prefix24p9u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at205p24l9m18r65421 : Cell 205 823 24 9 18 true 65421 :=
  at205p24l9batch0Ok.1

theorem at205p24l9m18r65423 : Cell 205 823 24 9 18 true 65423 :=
  at205p24l9batch0Ok.2.1

private def at205p50l10batch0 : List Branch :=
  [⟨17, true, 65421, [], 0x009213890000⟩,
   ⟨17, true, 65423, [], 0x0f8f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p50l10batch0Ok : proved 205 823 50 10 at205p50l10batch0 := by
  apply History.verify_sound (p := prefix50p10u205) prefix50p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at205p50l10m18r65421 : Cell 205 823 50 10 18 true 65421 :=
  at205p50l10batch0Ok.1

theorem at205p50l10m18r65423 : Cell 205 823 50 10 18 true 65423 :=
  at205p50l10batch0Ok.2.1

private def at205p51l10batch0 : List Branch :=
  [⟨17, true, 65421, [], 0x0092⟩,
   ⟨17, true, 65423, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p51l10batch0Ok : proved 205 823 51 10 at205p51l10batch0 := by
  apply History.verify_sound (p := prefix51p10u205) prefix51p10u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at205p51l10m18r65421 : Cell 205 823 51 10 18 true 65421 :=
  at205p51l10batch0Ok.1

theorem at205p51l10m18r65423 : Cell 205 823 51 10 18 true 65423 :=
  at205p51l10batch0Ok.2.1

private def at205p12l8batch0 : List Branch :=
  [⟨17, false, 65422, [], 0x0092⟩,
   ⟨17, false, 65421, [], 0x0e91⟩,
   ⟨17, true, 65420, [], 0x0092⟩,
   ⟨17, true, 65422, [], 0x0092⟩,
   ⟨17, true, 65419, [], 0x0f8f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p12l8batch0Ok : proved 205 823 12 8 at205p12l8batch0 := by
  apply History.verify_sound (p := prefix12p8u205) prefix12p8u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at205p12l8a18r65422 : Cell 205 823 12 8 18 false 65422 :=
  at205p12l8batch0Ok.1

theorem at205p12l8a18r65421 : Cell 205 823 12 8 18 false 65421 :=
  at205p12l8batch0Ok.2.1

theorem at205p12l8m18r65420 : Cell 205 823 12 8 18 true 65420 :=
  at205p12l8batch0Ok.2.2.1

theorem at205p12l8m18r65422 : Cell 205 823 12 8 18 true 65422 :=
  at205p12l8batch0Ok.2.2.2.1

theorem at205p12l8m18r65419 : Cell 205 823 12 8 18 true 65419 :=
  at205p12l8batch0Ok.2.2.2.2.1

theorem at205p12l8m18r65421 : Cell 205 823 12 8 18 true 65421 :=
  (Cell.halves (i := 12) (l := 8) at205p24l9m18r65421 (Cell.halves (i := 25) (l := 9) at205p50l10m18r65421 at205p51l10m18r65421))

theorem at205p12l8m18r65423 : Cell 205 823 12 8 18 true 65423 :=
  (Cell.halves (i := 12) (l := 8) at205p24l9m18r65423 (Cell.halves (i := 25) (l := 9) at205p50l10m18r65423 at205p51l10m18r65423))

private def at205p13l8batch0 : List Branch :=
  [⟨17, false, 65422, [], 0x0d91⟩,
   ⟨17, false, 65421, [], 0x0092⟩,
   ⟨17, true, 65420, [], 0x0e91⟩,
   ⟨17, true, 65422, [], 0x0e91⟩,
   ⟨17, true, 65421, [], 0x0092⟩,
   ⟨17, true, 65419, [], 0x0092⟩,
   ⟨17, true, 65423, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p13l8batch0Ok : proved 205 823 13 8 at205p13l8batch0 := by
  apply History.verify_sound (p := prefix13p8u205) prefix13p8u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at205p13l8a18r65422 : Cell 205 823 13 8 18 false 65422 :=
  at205p13l8batch0Ok.1

theorem at205p13l8a18r65421 : Cell 205 823 13 8 18 false 65421 :=
  at205p13l8batch0Ok.2.1

theorem at205p13l8m18r65420 : Cell 205 823 13 8 18 true 65420 :=
  at205p13l8batch0Ok.2.2.1

theorem at205p13l8m18r65422 : Cell 205 823 13 8 18 true 65422 :=
  at205p13l8batch0Ok.2.2.2.1

theorem at205p13l8m18r65421 : Cell 205 823 13 8 18 true 65421 :=
  at205p13l8batch0Ok.2.2.2.2.1

theorem at205p13l8m18r65419 : Cell 205 823 13 8 18 true 65419 :=
  at205p13l8batch0Ok.2.2.2.2.2.1

theorem at205p13l8m18r65423 : Cell 205 823 13 8 18 true 65423 :=
  at205p13l8batch0Ok.2.2.2.2.2.2.1

private def at205p6l7batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0d91⟩,
   ⟨17, false, 65420, [], 0x0e91⟩,
   ⟨17, false, 65425, [], 0x0d91⟩,
   ⟨17, false, 65419, [], 0x0e91⟩,
   ⟨17, false, 65423, [], 0x0e91⟩,
   ⟨17, true, 65424, [], 0x1191⟩,
   ⟨17, true, 65416, [], 0x0d91⟩,
   ⟨17, true, 65426, [], 0x0e8f⟩,
   ⟨17, true, 65418, [], 0x0e91⟩,
   ⟨17, true, 65425, [], 0x0e91⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p6l7batch0Ok : proved 205 823 6 7 at205p6l7batch0 := by
  apply History.verify_sound (p := prefix6p7u205) prefix6p7u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at205p6l7a18r65424 : Cell 205 823 6 7 18 false 65424 :=
  at205p6l7batch0Ok.1

theorem at205p6l7a18r65420 : Cell 205 823 6 7 18 false 65420 :=
  at205p6l7batch0Ok.2.1

theorem at205p6l7a18r65425 : Cell 205 823 6 7 18 false 65425 :=
  at205p6l7batch0Ok.2.2.1

theorem at205p6l7a18r65419 : Cell 205 823 6 7 18 false 65419 :=
  at205p6l7batch0Ok.2.2.2.1

theorem at205p6l7a18r65423 : Cell 205 823 6 7 18 false 65423 :=
  at205p6l7batch0Ok.2.2.2.2.1

theorem at205p6l7m18r65424 : Cell 205 823 6 7 18 true 65424 :=
  at205p6l7batch0Ok.2.2.2.2.2.1

theorem at205p6l7m18r65416 : Cell 205 823 6 7 18 true 65416 :=
  at205p6l7batch0Ok.2.2.2.2.2.2.1

theorem at205p6l7m18r65426 : Cell 205 823 6 7 18 true 65426 :=
  at205p6l7batch0Ok.2.2.2.2.2.2.2.1

theorem at205p6l7m18r65418 : Cell 205 823 6 7 18 true 65418 :=
  at205p6l7batch0Ok.2.2.2.2.2.2.2.2.1

theorem at205p6l7m18r65425 : Cell 205 823 6 7 18 true 65425 :=
  at205p6l7batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at205p6l7a18r65422 : Cell 205 823 6 7 18 false 65422 :=
  (Cell.halves (i := 6) (l := 7) at205p12l8a18r65422 at205p13l8a18r65422)

theorem at205p6l7a18r65421 : Cell 205 823 6 7 18 false 65421 :=
  (Cell.halves (i := 6) (l := 7) at205p12l8a18r65421 at205p13l8a18r65421)

theorem at205p6l7m18r65420 : Cell 205 823 6 7 18 true 65420 :=
  (Cell.halves (i := 6) (l := 7) at205p12l8m18r65420 at205p13l8m18r65420)

theorem at205p6l7m18r65422 : Cell 205 823 6 7 18 true 65422 :=
  (Cell.halves (i := 6) (l := 7) at205p12l8m18r65422 at205p13l8m18r65422)

theorem at205p6l7m18r65421 : Cell 205 823 6 7 18 true 65421 :=
  (Cell.halves (i := 6) (l := 7) at205p12l8m18r65421 at205p13l8m18r65421)

theorem at205p6l7m18r65419 : Cell 205 823 6 7 18 true 65419 :=
  (Cell.halves (i := 6) (l := 7) at205p12l8m18r65419 at205p13l8m18r65419)

theorem at205p6l7m18r65423 : Cell 205 823 6 7 18 true 65423 :=
  (Cell.halves (i := 6) (l := 7) at205p12l8m18r65423 at205p13l8m18r65423)

private def at205p14l8batch0 : List Branch :=
  [⟨17, true, 65422, [], 0x0092⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p14l8batch0Ok : proved 205 823 14 8 at205p14l8batch0 := by
  apply History.verify_sound (p := prefix14p8u205) prefix14p8u205Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at205p14l8m18r65422 : Cell 205 823 14 8 18 true 65422 :=
  at205p14l8batch0Ok.1

private def at205p15l8batch0 : List Branch :=
  [⟨17, true, 65422, [], 0x0d91⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p15l8batch0Ok : proved 205 823 15 8 at205p15l8batch0 := by
  apply History.verify_sound (p := prefix15p8u205) prefix15p8u205Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at205p15l8m18r65422 : Cell 205 823 15 8 18 true 65422 :=
  at205p15l8batch0Ok.1

private def at205p7l7batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0d91⟩,
   ⟨17, false, 65420, [], 0x0092⟩,
   ⟨17, false, 65422, [], 0x0092⟩,
   ⟨17, false, 65425, [], 0x0c90⟩,
   ⟨17, false, 65421, [], 0x0e90⟩,
   ⟨17, false, 65419, [], 0x0e90⟩,
   ⟨17, false, 65423, [], 0x0e90⟩,
   ⟨17, true, 65424, [], 0x0e91⟩,
   ⟨17, true, 65416, [], 0x0e8c⟩,
   ⟨17, true, 65420, [], 0x0e91⟩,
   ⟨17, true, 65426, [], 0x0092⟩,
   ⟨17, true, 65418, [], 0x0d91⟩,
   ⟨17, true, 65425, [], 0x0d91⟩,
   ⟨17, true, 65421, [], 0x1191⟩,
   ⟨17, true, 65419, [], 0x0e91⟩,
   ⟨17, true, 65423, [], 0x0f91⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at205p7l7batch0Ok : proved 205 823 7 7 at205p7l7batch0 := by
  apply History.verify_sound (p := prefix7p7u205) prefix7p7u205Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at205p7l7a18r65424 : Cell 205 823 7 7 18 false 65424 :=
  at205p7l7batch0Ok.1

theorem at205p7l7a18r65420 : Cell 205 823 7 7 18 false 65420 :=
  at205p7l7batch0Ok.2.1

theorem at205p7l7a18r65422 : Cell 205 823 7 7 18 false 65422 :=
  at205p7l7batch0Ok.2.2.1

theorem at205p7l7a18r65425 : Cell 205 823 7 7 18 false 65425 :=
  at205p7l7batch0Ok.2.2.2.1

theorem at205p7l7a18r65421 : Cell 205 823 7 7 18 false 65421 :=
  at205p7l7batch0Ok.2.2.2.2.1

theorem at205p7l7a18r65419 : Cell 205 823 7 7 18 false 65419 :=
  at205p7l7batch0Ok.2.2.2.2.2.1

theorem at205p7l7a18r65423 : Cell 205 823 7 7 18 false 65423 :=
  at205p7l7batch0Ok.2.2.2.2.2.2.1

theorem at205p7l7m18r65424 : Cell 205 823 7 7 18 true 65424 :=
  at205p7l7batch0Ok.2.2.2.2.2.2.2.1

theorem at205p7l7m18r65416 : Cell 205 823 7 7 18 true 65416 :=
  at205p7l7batch0Ok.2.2.2.2.2.2.2.2.1

theorem at205p7l7m18r65420 : Cell 205 823 7 7 18 true 65420 :=
  at205p7l7batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at205p7l7m18r65426 : Cell 205 823 7 7 18 true 65426 :=
  at205p7l7batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at205p7l7m18r65418 : Cell 205 823 7 7 18 true 65418 :=
  at205p7l7batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p7l7m18r65425 : Cell 205 823 7 7 18 true 65425 :=
  at205p7l7batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p7l7m18r65421 : Cell 205 823 7 7 18 true 65421 :=
  at205p7l7batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p7l7m18r65419 : Cell 205 823 7 7 18 true 65419 :=
  at205p7l7batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p7l7m18r65423 : Cell 205 823 7 7 18 true 65423 :=
  at205p7l7batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at205p7l7m18r65422 : Cell 205 823 7 7 18 true 65422 :=
  (Cell.halves (i := 7) (l := 7) at205p14l8m18r65422 at205p15l8m18r65422)

end CollatzLocal.Narrow.TwinClaim
end
