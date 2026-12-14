module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAF
public import Level.Count.Angles.PrefixAJ
public import Level.Count.Angles.PrefixK
public import Level.Count.Angles.PrefixBG
public import Level.Count.Angles.PrefixAR
public import Level.Count.Angles.PrefixP

/-! # The unmarked estimate at binary skip 141 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at141p8l10batch0 : List Branch :=
  [⟨17, false, 65456, [], 0x0d69⟩,
   ⟨17, false, 65454, [], 0x0c6b⟩,
   ⟨17, false, 65455, [], 0x0d6a⟩,
   ⟨17, true, 65456, [], 0x0e6b⟩,
   ⟨17, true, 65454, [], 0x0f6a⟩,
   ⟨17, true, 65457, [], 0x0d6b⟩,
   ⟨17, true, 65453, [], 0x0d6b⟩,
   ⟨17, true, 65455, [], 0x0e6b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p8l10batch0Ok : proved 141 802 8 10 at141p8l10batch0 := by
  apply History.verify_sound (p := prefix8p10u141) prefix8p10u141Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at141p8l10a18r65456 : Cell 141 802 8 10 18 false 65456 :=
  at141p8l10batch0Ok.1

theorem at141p8l10a18r65454 : Cell 141 802 8 10 18 false 65454 :=
  at141p8l10batch0Ok.2.1

theorem at141p8l10a18r65455 : Cell 141 802 8 10 18 false 65455 :=
  at141p8l10batch0Ok.2.2.1

theorem at141p8l10m18r65456 : Cell 141 802 8 10 18 true 65456 :=
  at141p8l10batch0Ok.2.2.2.1

theorem at141p8l10m18r65454 : Cell 141 802 8 10 18 true 65454 :=
  at141p8l10batch0Ok.2.2.2.2.1

theorem at141p8l10m18r65457 : Cell 141 802 8 10 18 true 65457 :=
  at141p8l10batch0Ok.2.2.2.2.2.1

theorem at141p8l10m18r65453 : Cell 141 802 8 10 18 true 65453 :=
  at141p8l10batch0Ok.2.2.2.2.2.2.1

theorem at141p8l10m18r65455 : Cell 141 802 8 10 18 true 65455 :=
  at141p8l10batch0Ok.2.2.2.2.2.2.2.1

private def at141p9l10batch0 : List Branch :=
  [⟨17, false, 65456, [], 0x0c6b⟩,
   ⟨17, false, 65454, [], 0x0d6a⟩,
   ⟨17, false, 65455, [], 0x0c6b⟩,
   ⟨17, true, 65456, [], 0x1169⟩,
   ⟨17, true, 65454, [], 0x0e6b⟩,
   ⟨17, true, 65457, [], 0x0c6b13620000⟩,
   ⟨17, true, 65453, [], 0x0e6a⟩,
   ⟨17, true, 65455, [], 0x0f6a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p9l10batch0Ok : proved 141 802 9 10 at141p9l10batch0 := by
  apply History.verify_sound (p := prefix9p10u141) prefix9p10u141Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at141p9l10a18r65456 : Cell 141 802 9 10 18 false 65456 :=
  at141p9l10batch0Ok.1

theorem at141p9l10a18r65454 : Cell 141 802 9 10 18 false 65454 :=
  at141p9l10batch0Ok.2.1

theorem at141p9l10a18r65455 : Cell 141 802 9 10 18 false 65455 :=
  at141p9l10batch0Ok.2.2.1

theorem at141p9l10m18r65456 : Cell 141 802 9 10 18 true 65456 :=
  at141p9l10batch0Ok.2.2.2.1

theorem at141p9l10m18r65454 : Cell 141 802 9 10 18 true 65454 :=
  at141p9l10batch0Ok.2.2.2.2.1

theorem at141p9l10m18r65457 : Cell 141 802 9 10 18 true 65457 :=
  at141p9l10batch0Ok.2.2.2.2.2.1

theorem at141p9l10m18r65453 : Cell 141 802 9 10 18 true 65453 :=
  at141p9l10batch0Ok.2.2.2.2.2.2.1

theorem at141p9l10m18r65455 : Cell 141 802 9 10 18 true 65455 :=
  at141p9l10batch0Ok.2.2.2.2.2.2.2.1

private def at141p4l9batch0 : List Branch :=
  [⟨17, false, 65452, [], 0x0d6a⟩,
   ⟨17, false, 65457, [], 0x0e68⟩,
   ⟨17, false, 65453, [], 0x0e6a⟩,
   ⟨17, false, 65451, [], 0x0c6a⟩,
   ⟨17, true, 65452, [], 0x0e6a⟩,
   ⟨17, true, 65458, [], 0x0d6a⟩,
   ⟨17, true, 65449, [], 0x0c6a⟩,
   ⟨17, true, 65451, [], 0x0d6a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p4l9batch0Ok : proved 141 802 4 9 at141p4l9batch0 := by
  apply History.verify_sound (p := prefix4p9u141) prefix4p9u141Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at141p4l9a18r65452 : Cell 141 802 4 9 18 false 65452 :=
  at141p4l9batch0Ok.1

theorem at141p4l9a18r65457 : Cell 141 802 4 9 18 false 65457 :=
  at141p4l9batch0Ok.2.1

theorem at141p4l9a18r65453 : Cell 141 802 4 9 18 false 65453 :=
  at141p4l9batch0Ok.2.2.1

theorem at141p4l9a18r65451 : Cell 141 802 4 9 18 false 65451 :=
  at141p4l9batch0Ok.2.2.2.1

theorem at141p4l9m18r65452 : Cell 141 802 4 9 18 true 65452 :=
  at141p4l9batch0Ok.2.2.2.2.1

theorem at141p4l9m18r65458 : Cell 141 802 4 9 18 true 65458 :=
  at141p4l9batch0Ok.2.2.2.2.2.1

theorem at141p4l9m18r65449 : Cell 141 802 4 9 18 true 65449 :=
  at141p4l9batch0Ok.2.2.2.2.2.2.1

theorem at141p4l9m18r65451 : Cell 141 802 4 9 18 true 65451 :=
  at141p4l9batch0Ok.2.2.2.2.2.2.2.1

theorem at141p4l9a18r65456 : Cell 141 802 4 9 18 false 65456 :=
  (Cell.halves (i := 4) (l := 9) at141p8l10a18r65456 at141p9l10a18r65456)

theorem at141p4l9a18r65454 : Cell 141 802 4 9 18 false 65454 :=
  (Cell.halves (i := 4) (l := 9) at141p8l10a18r65454 at141p9l10a18r65454)

theorem at141p4l9a18r65455 : Cell 141 802 4 9 18 false 65455 :=
  (Cell.halves (i := 4) (l := 9) at141p8l10a18r65455 at141p9l10a18r65455)

theorem at141p4l9m18r65456 : Cell 141 802 4 9 18 true 65456 :=
  (Cell.halves (i := 4) (l := 9) at141p8l10m18r65456 at141p9l10m18r65456)

theorem at141p4l9m18r65454 : Cell 141 802 4 9 18 true 65454 :=
  (Cell.halves (i := 4) (l := 9) at141p8l10m18r65454 at141p9l10m18r65454)

theorem at141p4l9m18r65457 : Cell 141 802 4 9 18 true 65457 :=
  (Cell.halves (i := 4) (l := 9) at141p8l10m18r65457 at141p9l10m18r65457)

theorem at141p4l9m18r65453 : Cell 141 802 4 9 18 true 65453 :=
  (Cell.halves (i := 4) (l := 9) at141p8l10m18r65453 at141p9l10m18r65453)

theorem at141p4l9m18r65455 : Cell 141 802 4 9 18 true 65455 :=
  (Cell.halves (i := 4) (l := 9) at141p8l10m18r65455 at141p9l10m18r65455)

private def at141p10l10batch0 : List Branch :=
  [⟨17, false, 65455, [], 0x0d69⟩,
   ⟨17, true, 65456, [], 0x0d6b⟩,
   ⟨17, true, 65454, [], 0x0d6c1469000013620000⟩,
   ⟨17, true, 65455, [], 0x0e6b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p10l10batch0Ok : proved 141 802 10 10 at141p10l10batch0 := by
  apply History.verify_sound (p := prefix10p10u141) prefix10p10u141Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at141p10l10a18r65455 : Cell 141 802 10 10 18 false 65455 :=
  at141p10l10batch0Ok.1

theorem at141p10l10m18r65456 : Cell 141 802 10 10 18 true 65456 :=
  at141p10l10batch0Ok.2.1

theorem at141p10l10m18r65454 : Cell 141 802 10 10 18 true 65454 :=
  at141p10l10batch0Ok.2.2.1

theorem at141p10l10m18r65455 : Cell 141 802 10 10 18 true 65455 :=
  at141p10l10batch0Ok.2.2.2.1

private def at141p11l10batch0 : List Branch :=
  [⟨17, false, 65455, [], 0x0c6b⟩,
   ⟨17, true, 65456, [], 0x0e6a⟩,
   ⟨17, true, 65454, [], 0x0d6b⟩,
   ⟨17, true, 65455, [], 0x0e6a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p11l10batch0Ok : proved 141 802 11 10 at141p11l10batch0 := by
  apply History.verify_sound (p := prefix11p10u141) prefix11p10u141Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at141p11l10a18r65455 : Cell 141 802 11 10 18 false 65455 :=
  at141p11l10batch0Ok.1

theorem at141p11l10m18r65456 : Cell 141 802 11 10 18 true 65456 :=
  at141p11l10batch0Ok.2.1

theorem at141p11l10m18r65454 : Cell 141 802 11 10 18 true 65454 :=
  at141p11l10batch0Ok.2.2.1

theorem at141p11l10m18r65455 : Cell 141 802 11 10 18 true 65455 :=
  at141p11l10batch0Ok.2.2.2.1

private def at141p5l9batch0 : List Branch :=
  [⟨17, false, 65456, [], 0x0d6a⟩,
   ⟨17, false, 65452, [], 0x0d69⟩,
   ⟨17, false, 65454, [], 0x0e6a⟩,
   ⟨17, false, 65457, [], 0x0c6a⟩,
   ⟨17, false, 65453, [], 0x0e69⟩,
   ⟨17, false, 65451, [], 0x0c69⟩,
   ⟨17, true, 65452, [], 0x0d6a⟩,
   ⟨17, true, 65458, [], 0x0e68⟩,
   ⟨17, true, 65457, [], 0x0e6a⟩,
   ⟨17, true, 65449, [], 0x0d67⟩,
   ⟨17, true, 65453, [], 0x0f6a⟩,
   ⟨17, true, 65451, [], 0x0c6a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p5l9batch0Ok : proved 141 802 5 9 at141p5l9batch0 := by
  apply History.verify_sound (p := prefix5p9u141) prefix5p9u141Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at141p5l9a18r65456 : Cell 141 802 5 9 18 false 65456 :=
  at141p5l9batch0Ok.1

theorem at141p5l9a18r65452 : Cell 141 802 5 9 18 false 65452 :=
  at141p5l9batch0Ok.2.1

theorem at141p5l9a18r65454 : Cell 141 802 5 9 18 false 65454 :=
  at141p5l9batch0Ok.2.2.1

theorem at141p5l9a18r65457 : Cell 141 802 5 9 18 false 65457 :=
  at141p5l9batch0Ok.2.2.2.1

theorem at141p5l9a18r65453 : Cell 141 802 5 9 18 false 65453 :=
  at141p5l9batch0Ok.2.2.2.2.1

theorem at141p5l9a18r65451 : Cell 141 802 5 9 18 false 65451 :=
  at141p5l9batch0Ok.2.2.2.2.2.1

theorem at141p5l9m18r65452 : Cell 141 802 5 9 18 true 65452 :=
  at141p5l9batch0Ok.2.2.2.2.2.2.1

theorem at141p5l9m18r65458 : Cell 141 802 5 9 18 true 65458 :=
  at141p5l9batch0Ok.2.2.2.2.2.2.2.1

theorem at141p5l9m18r65457 : Cell 141 802 5 9 18 true 65457 :=
  at141p5l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at141p5l9m18r65449 : Cell 141 802 5 9 18 true 65449 :=
  at141p5l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at141p5l9m18r65453 : Cell 141 802 5 9 18 true 65453 :=
  at141p5l9batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at141p5l9m18r65451 : Cell 141 802 5 9 18 true 65451 :=
  at141p5l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at141p5l9a18r65455 : Cell 141 802 5 9 18 false 65455 :=
  (Cell.halves (i := 5) (l := 9) at141p10l10a18r65455 at141p11l10a18r65455)

theorem at141p5l9m18r65456 : Cell 141 802 5 9 18 true 65456 :=
  (Cell.halves (i := 5) (l := 9) at141p10l10m18r65456 at141p11l10m18r65456)

theorem at141p5l9m18r65454 : Cell 141 802 5 9 18 true 65454 :=
  (Cell.halves (i := 5) (l := 9) at141p10l10m18r65454 at141p11l10m18r65454)

theorem at141p5l9m18r65455 : Cell 141 802 5 9 18 true 65455 :=
  (Cell.halves (i := 5) (l := 9) at141p10l10m18r65455 at141p11l10m18r65455)

end CollatzLocal.Narrow.TwinClaim
end
