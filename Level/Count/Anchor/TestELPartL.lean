module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBI
public import Level.Count.Angles.PrefixBK
public import Level.Count.Angles.PrefixU
public import Level.Count.Angles.PrefixBL
public import Level.Count.Angles.PrefixBN
public import Level.Count.Angles.PrefixZ

/-! # The unmarked estimate at binary skip 141 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at141p12l10batch0 : List Branch :=
  [⟨17, false, 65454, [], 0x0c6b⟩,
   ⟨17, true, 65455, [], 0x0d6b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p12l10batch0Ok : proved 141 802 12 10 at141p12l10batch0 := by
  apply History.verify_sound (p := prefix12p10u141) prefix12p10u141Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at141p12l10a18r65454 : Cell 141 802 12 10 18 false 65454 :=
  at141p12l10batch0Ok.1

theorem at141p12l10m18r65455 : Cell 141 802 12 10 18 true 65455 :=
  at141p12l10batch0Ok.2.1

private def at141p13l10batch0 : List Branch :=
  [⟨17, false, 65454, [], 0x0d68⟩,
   ⟨17, true, 65455, [], 0x0d6b13620000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p13l10batch0Ok : proved 141 802 13 10 at141p13l10batch0 := by
  apply History.verify_sound (p := prefix13p10u141) prefix13p10u141Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at141p13l10a18r65454 : Cell 141 802 13 10 18 false 65454 :=
  at141p13l10batch0Ok.1

theorem at141p13l10m18r65455 : Cell 141 802 13 10 18 true 65455 :=
  at141p13l10batch0Ok.2.1

private def at141p6l9batch0 : List Branch :=
  [⟨17, false, 65456, [], 0x0d6a⟩,
   ⟨17, false, 65455, [], 0x0d6a⟩,
   ⟨17, true, 65456, [], 0x0f6a⟩,
   ⟨17, true, 65452, [], 0x0d69⟩,
   ⟨17, true, 65454, [], 0x0f6a⟩,
   ⟨17, true, 65457, [], 0x0e6a⟩,
   ⟨17, true, 65453, [], 0x0f69⟩,
   ⟨17, true, 65451, [], 0x0d68⟩,
   ⟨17, true, 65447, [], 0x0e65⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p6l9batch0Ok : proved 141 802 6 9 at141p6l9batch0 := by
  apply History.verify_sound (p := prefix6p9u141) prefix6p9u141Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at141p6l9a18r65456 : Cell 141 802 6 9 18 false 65456 :=
  at141p6l9batch0Ok.1

theorem at141p6l9a18r65455 : Cell 141 802 6 9 18 false 65455 :=
  at141p6l9batch0Ok.2.1

theorem at141p6l9m18r65456 : Cell 141 802 6 9 18 true 65456 :=
  at141p6l9batch0Ok.2.2.1

theorem at141p6l9m18r65452 : Cell 141 802 6 9 18 true 65452 :=
  at141p6l9batch0Ok.2.2.2.1

theorem at141p6l9m18r65454 : Cell 141 802 6 9 18 true 65454 :=
  at141p6l9batch0Ok.2.2.2.2.1

theorem at141p6l9m18r65457 : Cell 141 802 6 9 18 true 65457 :=
  at141p6l9batch0Ok.2.2.2.2.2.1

theorem at141p6l9m18r65453 : Cell 141 802 6 9 18 true 65453 :=
  at141p6l9batch0Ok.2.2.2.2.2.2.1

theorem at141p6l9m18r65451 : Cell 141 802 6 9 18 true 65451 :=
  at141p6l9batch0Ok.2.2.2.2.2.2.2.1

theorem at141p6l9m18r65447 : Cell 141 802 6 9 18 true 65447 :=
  at141p6l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at141p6l9a18r65454 : Cell 141 802 6 9 18 false 65454 :=
  (Cell.halves (i := 6) (l := 9) at141p12l10a18r65454 at141p13l10a18r65454)

theorem at141p6l9m18r65455 : Cell 141 802 6 9 18 true 65455 :=
  (Cell.halves (i := 6) (l := 9) at141p12l10m18r65455 at141p13l10m18r65455)

private def at141p14l10batch0 : List Branch :=
  [⟨17, false, 65456, [], 0x0d67⟩,
   ⟨17, true, 65456, [], 0x0c6b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p14l10batch0Ok : proved 141 802 14 10 at141p14l10batch0 := by
  apply History.verify_sound (p := prefix14p10u141) prefix14p10u141Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at141p14l10a18r65456 : Cell 141 802 14 10 18 false 65456 :=
  at141p14l10batch0Ok.1

theorem at141p14l10m18r65456 : Cell 141 802 14 10 18 true 65456 :=
  at141p14l10batch0Ok.2.1

private def at141p15l10batch0 : List Branch :=
  [⟨17, false, 65456, [], 0x0b6b⟩,
   ⟨17, true, 65456, [], 0x0e69⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p15l10batch0Ok : proved 141 802 15 10 at141p15l10batch0 := by
  apply History.verify_sound (p := prefix15p10u141) prefix15p10u141Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at141p15l10a18r65456 : Cell 141 802 15 10 18 false 65456 :=
  at141p15l10batch0Ok.1

theorem at141p15l10m18r65456 : Cell 141 802 15 10 18 true 65456 :=
  at141p15l10batch0Ok.2.1

private def at141p7l9batch0 : List Branch :=
  [⟨17, false, 65454, [], 0x0c6a⟩,
   ⟨17, false, 65455, [], 0x0d6a⟩,
   ⟨17, true, 65452, [], 0x0c6a⟩,
   ⟨17, true, 65454, [], 0x0e6a⟩,
   ⟨17, true, 65457, [], 0x0e69⟩,
   ⟨17, true, 65453, [], 0x0d6a⟩,
   ⟨17, true, 65451, [], 0x0c6a⟩,
   ⟨17, true, 65447, [], 0x0b6a⟩,
   ⟨17, true, 65455, [], 0x0e6a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p7l9batch0Ok : proved 141 802 7 9 at141p7l9batch0 := by
  apply History.verify_sound (p := prefix7p9u141) prefix7p9u141Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at141p7l9a18r65454 : Cell 141 802 7 9 18 false 65454 :=
  at141p7l9batch0Ok.1

theorem at141p7l9a18r65455 : Cell 141 802 7 9 18 false 65455 :=
  at141p7l9batch0Ok.2.1

theorem at141p7l9m18r65452 : Cell 141 802 7 9 18 true 65452 :=
  at141p7l9batch0Ok.2.2.1

theorem at141p7l9m18r65454 : Cell 141 802 7 9 18 true 65454 :=
  at141p7l9batch0Ok.2.2.2.1

theorem at141p7l9m18r65457 : Cell 141 802 7 9 18 true 65457 :=
  at141p7l9batch0Ok.2.2.2.2.1

theorem at141p7l9m18r65453 : Cell 141 802 7 9 18 true 65453 :=
  at141p7l9batch0Ok.2.2.2.2.2.1

theorem at141p7l9m18r65451 : Cell 141 802 7 9 18 true 65451 :=
  at141p7l9batch0Ok.2.2.2.2.2.2.1

theorem at141p7l9m18r65447 : Cell 141 802 7 9 18 true 65447 :=
  at141p7l9batch0Ok.2.2.2.2.2.2.2.1

theorem at141p7l9m18r65455 : Cell 141 802 7 9 18 true 65455 :=
  at141p7l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at141p7l9a18r65456 : Cell 141 802 7 9 18 false 65456 :=
  (Cell.halves (i := 7) (l := 9) at141p14l10a18r65456 at141p15l10a18r65456)

theorem at141p7l9m18r65456 : Cell 141 802 7 9 18 true 65456 :=
  (Cell.halves (i := 7) (l := 9) at141p14l10m18r65456 at141p15l10m18r65456)

end CollatzLocal.Narrow.TwinClaim
end
