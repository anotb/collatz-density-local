module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBA
public import Level.Count.Angles.PrefixBB
public import Level.Count.Angles.PrefixAE
public import Level.Count.Angles.PrefixAI
public import Level.Count.Angles.PrefixJ
public import Level.Count.Angles.PrefixAN
public import Level.Count.Angles.PrefixAQ

/-! # The unmarked estimate at binary skip 141 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at141p16l10batch0 : List Branch :=
  [⟨17, false, 65452, [], 0x0b6b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p16l10batch0Ok : proved 141 802 16 10 at141p16l10batch0 := by
  apply History.verify_sound (p := prefix16p10u141) prefix16p10u141Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at141p16l10a18r65452 : Cell 141 802 16 10 18 false 65452 :=
  at141p16l10batch0Ok.1

private def at141p17l10batch0 : List Branch :=
  [⟨17, false, 65452, [], 0x0d66⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p17l10batch0Ok : proved 141 802 17 10 at141p17l10batch0 := by
  apply History.verify_sound (p := prefix17p10u141) prefix17p10u141Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at141p17l10a18r65452 : Cell 141 802 17 10 18 false 65452 :=
  at141p17l10batch0Ok.1

private def at141p8l9batch0 : List Branch :=
  [⟨17, false, 65454, [], 0x0c6a⟩,
   ⟨17, false, 65453, [], 0x0d68⟩,
   ⟨17, false, 65455, [], 0x0d69⟩,
   ⟨17, true, 65456, [], 0x0e6a⟩,
   ⟨17, true, 65452, [], 0x0c6a⟩,
   ⟨17, true, 65454, [], 0x0e69⟩,
   ⟨17, true, 65453, [], 0x0d6a⟩,
   ⟨17, true, 65455, [], 0x0e6a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p8l9batch0Ok : proved 141 802 8 9 at141p8l9batch0 := by
  apply History.verify_sound (p := prefix8p9u141) prefix8p9u141Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at141p8l9a18r65454 : Cell 141 802 8 9 18 false 65454 :=
  at141p8l9batch0Ok.1

theorem at141p8l9a18r65453 : Cell 141 802 8 9 18 false 65453 :=
  at141p8l9batch0Ok.2.1

theorem at141p8l9a18r65455 : Cell 141 802 8 9 18 false 65455 :=
  at141p8l9batch0Ok.2.2.1

theorem at141p8l9m18r65456 : Cell 141 802 8 9 18 true 65456 :=
  at141p8l9batch0Ok.2.2.2.1

theorem at141p8l9m18r65452 : Cell 141 802 8 9 18 true 65452 :=
  at141p8l9batch0Ok.2.2.2.2.1

theorem at141p8l9m18r65454 : Cell 141 802 8 9 18 true 65454 :=
  at141p8l9batch0Ok.2.2.2.2.2.1

theorem at141p8l9m18r65453 : Cell 141 802 8 9 18 true 65453 :=
  at141p8l9batch0Ok.2.2.2.2.2.2.1

theorem at141p8l9m18r65455 : Cell 141 802 8 9 18 true 65455 :=
  at141p8l9batch0Ok.2.2.2.2.2.2.2.1

theorem at141p8l9a18r65452 : Cell 141 802 8 9 18 false 65452 :=
  (Cell.halves (i := 8) (l := 9) at141p16l10a18r65452 at141p17l10a18r65452)

private def at141p9l9batch0 : List Branch :=
  [⟨17, false, 65452, [], 0x0b6a⟩,
   ⟨17, false, 65454, [], 0x0c69⟩,
   ⟨17, false, 65453, [], 0x0c6a⟩,
   ⟨17, false, 65455, [], 0x0c6a⟩,
   ⟨17, true, 65456, [], 0x0d6a⟩,
   ⟨17, true, 65452, [], 0x0d68⟩,
   ⟨17, true, 65454, [], 0x0d6a⟩,
   ⟨17, true, 65453, [], 0x0e68⟩,
   ⟨17, true, 65455, [], 0x0e69⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p9l9batch0Ok : proved 141 802 9 9 at141p9l9batch0 := by
  apply History.verify_sound (p := prefix9p9u141) prefix9p9u141Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at141p9l9a18r65452 : Cell 141 802 9 9 18 false 65452 :=
  at141p9l9batch0Ok.1

theorem at141p9l9a18r65454 : Cell 141 802 9 9 18 false 65454 :=
  at141p9l9batch0Ok.2.1

theorem at141p9l9a18r65453 : Cell 141 802 9 9 18 false 65453 :=
  at141p9l9batch0Ok.2.2.1

theorem at141p9l9a18r65455 : Cell 141 802 9 9 18 false 65455 :=
  at141p9l9batch0Ok.2.2.2.1

theorem at141p9l9m18r65456 : Cell 141 802 9 9 18 true 65456 :=
  at141p9l9batch0Ok.2.2.2.2.1

theorem at141p9l9m18r65452 : Cell 141 802 9 9 18 true 65452 :=
  at141p9l9batch0Ok.2.2.2.2.2.1

theorem at141p9l9m18r65454 : Cell 141 802 9 9 18 true 65454 :=
  at141p9l9batch0Ok.2.2.2.2.2.2.1

theorem at141p9l9m18r65453 : Cell 141 802 9 9 18 true 65453 :=
  at141p9l9batch0Ok.2.2.2.2.2.2.2.1

theorem at141p9l9m18r65455 : Cell 141 802 9 9 18 true 65455 :=
  at141p9l9batch0Ok.2.2.2.2.2.2.2.2.1

private def at141p4l8batch0 : List Branch :=
  [⟨17, false, 65456, [], 0x0e6a⟩,
   ⟨11, false, 496, [], 0x0c66⟩,
   ⟨6, false, 8, [], 0x0b650b6500000c650c6600000c660c640000000000000c660e610c6700000d66000000000c650c66000000000c640c6500000c650c6600000000000000000c610c6600000b6500000b650b64000000000b650b6500000b640b650000000000000000⟩,
   ⟨17, false, 65458, [], 0x0c69⟩,
   ⟨6, false, 10, [], 0x0b650b6400000b650c640c660000000000000e660d6700000d6600000d630d67000000000c650c66000000000b650c650c6600000000000000000b650d610d6100000c65000000000b640b65000000000b650b6500000b650b640000000000000000⟩,
   ⟨6, false, 14, [(18, 65454)], 0x0b650b6400000b640c650c6600000000000000011269000011680000106900000f6700000e6700000d6600000c6500000b6500000b650c630c6600000000000000000b640b6500000b650b65000000000b650b6400000b650b650000000000000000⟩,
   ⟨12, false, 1809, [], 0x0d61⟩,
   ⟨17, false, 65457, [], 0x0d6a⟩,
   ⟨5, false, 9, [], 0x0c620c6500000b6500000b650b64000000000c650c6600000c660c65000000000b650b640000000000000a650b630b65000000000a640a640000000000000c660c6400000b6500000b650b65000000000c670e6300000d6600000c6600000c650c66000000000b650c650c6600000000000000000b650c660c64000000000b650b65000000000b650c640c66000000000c620c6600000b6500000000000000000000⟩,
   ⟨10, false, 37, [], 0x0d660d6200000c660000⟩,
   ⟨10, false, 53, [], 0x0b65⟩,
   ⟨10, false, 157, [], 0x0c610c610000⟩,
   ⟨10, false, 189, [], 0x0c660c650000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p4l8batch0Ok : proved 141 802 4 8 at141p4l8batch0 := by
  apply History.verify_sound (p := prefix4p8u141) prefix4p8u141Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨⟨(Cell.halves (i := 4) (l := 8) at141p8l9a18r65454 at141p9l9a18r65454), True.intro⟩, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at141p4l8a18r65456 : Cell 141 802 4 8 18 false 65456 :=
  at141p4l8batch0Ok.1

theorem at141p4l8a12r496 : Cell 141 802 4 8 12 false 496 :=
  at141p4l8batch0Ok.2.1

theorem at141p4l8a7r8 : Cell 141 802 4 8 7 false 8 :=
  at141p4l8batch0Ok.2.2.1

theorem at141p4l8a18r65458 : Cell 141 802 4 8 18 false 65458 :=
  at141p4l8batch0Ok.2.2.2.1

theorem at141p4l8a7r10 : Cell 141 802 4 8 7 false 10 :=
  at141p4l8batch0Ok.2.2.2.2.1

theorem at141p4l8a7r14 : Cell 141 802 4 8 7 false 14 :=
  at141p4l8batch0Ok.2.2.2.2.2.1

theorem at141p4l8a13r1809 : Cell 141 802 4 8 13 false 1809 :=
  at141p4l8batch0Ok.2.2.2.2.2.2.1

theorem at141p4l8a18r65457 : Cell 141 802 4 8 18 false 65457 :=
  at141p4l8batch0Ok.2.2.2.2.2.2.2.1

theorem at141p4l8a6r9 : Cell 141 802 4 8 6 false 9 :=
  at141p4l8batch0Ok.2.2.2.2.2.2.2.2.1

theorem at141p4l8a11r37 : Cell 141 802 4 8 11 false 37 :=
  at141p4l8batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at141p4l8a11r53 : Cell 141 802 4 8 11 false 53 :=
  at141p4l8batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at141p4l8a11r157 : Cell 141 802 4 8 11 false 157 :=
  at141p4l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at141p4l8a11r189 : Cell 141 802 4 8 11 false 189 :=
  at141p4l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

private def at141p4l8batch1 : List Branch :=
  [⟨6, false, 11, [], 0x0b650b6500000b640b65000000000c69116300000d6800000d6800000e6700000d6600000c6600000c660c65000000000c640c6600000c650c6600000000000000000b640b6500000c630c6100000b65000000000b640b6500000b650b650000000000000000⟩,
   ⟨5, true, 0, [(18, 65456)], 0x0c650c6600000c660c64000000000b650c660c6500000000000000011269000011680000106600000f6800000e6700000e610e61000000000c6600000c650c66000000000b650c640c6600000000000000000b650b6400000b650b64000000000b630b6500000b650b6500000000000000000b640b6500000b640b65000000000b650c630c66000000000b650b650000000000000c650c6600000c650c66000000000b640b65000000000b650c660d660e610e6100000000000000000c660c6500000c640c66000000000000000000000000⟩,
   ⟨10, true, 360, [], 0x0c660c650000⟩,
   ⟨10, true, 152, [], 0x0b62⟩,
   ⟨12, true, 164, [], 0x0d63⟩,
   ⟨8, true, 100, [], 0x0b650b6500000c640c6600000b6500000000⟩,
   ⟨9, true, 148, [], 0x0b650b650000⟩,
   ⟨10, true, 300, [], 0x0d660d6200000c660000⟩,
   ⟨5, true, 2, [], 0x0c640c6600000c660c65000000000b650c660c650000000000000e680f6100000e6700000d6600000c6600000c660c64000000000d620d6100000c6500000b650000000000000a650b650b63000000000b640b6500000b640b6500000000000000000b650c660d610d610000000000000c640c6600000b65000000000b650b6500000b650b640000000000000c630c6600000b6500000b640b65000000000b650c660c64000000000b650b6500000000000000000000⟩,
   ⟨10, true, 218, [], 0x0b65⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p4l8batch1Ok : proved 141 802 4 8 at141p4l8batch1 := by
  apply History.verify_sound (p := prefix4p8u141) prefix4p8u141Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨⟨(Cell.halves (i := 4) (l := 8) at141p8l9m18r65456 at141p9l9m18r65456), True.intro⟩, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at141p4l8a7r11 : Cell 141 802 4 8 7 false 11 :=
  at141p4l8batch1Ok.1

theorem at141p4l8m6r0 : Cell 141 802 4 8 6 true 0 :=
  at141p4l8batch1Ok.2.1

theorem at141p4l8m11r360 : Cell 141 802 4 8 11 true 360 :=
  at141p4l8batch1Ok.2.2.1

theorem at141p4l8m11r152 : Cell 141 802 4 8 11 true 152 :=
  at141p4l8batch1Ok.2.2.2.1

theorem at141p4l8m13r164 : Cell 141 802 4 8 13 true 164 :=
  at141p4l8batch1Ok.2.2.2.2.1

theorem at141p4l8m9r100 : Cell 141 802 4 8 9 true 100 :=
  at141p4l8batch1Ok.2.2.2.2.2.1

theorem at141p4l8m10r148 : Cell 141 802 4 8 10 true 148 :=
  at141p4l8batch1Ok.2.2.2.2.2.2.1

theorem at141p4l8m11r300 : Cell 141 802 4 8 11 true 300 :=
  at141p4l8batch1Ok.2.2.2.2.2.2.2.1

theorem at141p4l8m6r2 : Cell 141 802 4 8 6 true 2 :=
  at141p4l8batch1Ok.2.2.2.2.2.2.2.2.1

theorem at141p4l8m11r218 : Cell 141 802 4 8 11 true 218 :=
  at141p4l8batch1Ok.2.2.2.2.2.2.2.2.2.1

private def at141p4l8batch2 : List Branch :=
  [⟨5, true, 6, [], 0x0c660d670d64000000000c650c66000000000b650b65000000000c660c6500000c640c66000000000b630b650000000000000a650b650c610d670d6100000000000000000b640b6500000b640b6500000000000000000c630c6600000b6500000c650c6600000c640c660000000000000d660d6500000c6600000c650c66000000000b640b650000000000000b650c610c63000000000a6500000b640b6500000b650b6500000000000000000000⟩,
   ⟨11, true, 894, [], 0x0c62⟩,
   ⟨6, true, 1, [], 0x0b650b6400000b650b64000000000b650c660c63000000000b650b650000000000000c660c6400000b6500000b650b65000000000b640b6500000c660c6500000c660c6100000000000000000000⟩,
   ⟨17, true, 65457, [], 0x0e6a⟩,
   ⟨11, true, 585, [], 0x0c61⟩,
   ⟨12, true, 1849, [], 0x0d61⟩,
   ⟨10, true, 357, [], 0x0c660d660e610b67000000000000⟩,
   ⟨10, true, 373, [], 0x0c660d610d6100000000⟩,
   ⟨10, true, 131, [], 0x0d610d6100000c660000⟩,
   ⟨6, true, 19, [], 0x0c650c6600000c640c65000000000b650c640c660000000000000e660e6100000d6500000c6600000c630c66000000000b650b650000000000000a640b650b63000000000b650b6400000b650b650000000000000000⟩,
   ⟨11, true, 43, [], 0x0c66⟩,
   ⟨17, true, 65451, [], 0x0d69⟩,
   ⟨11, true, 699, [], 0x0c66⟩,
   ⟨11, true, 1015, [], 0x0c66⟩,
   ⟨13, true, 2223, [], 0x0e61⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p4l8batch2Ok : proved 141 802 4 8 at141p4l8batch2 := by
  apply History.verify_sound (p := prefix4p8u141) prefix4p8u141Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at141p4l8m6r6 : Cell 141 802 4 8 6 true 6 :=
  at141p4l8batch2Ok.1

theorem at141p4l8m12r894 : Cell 141 802 4 8 12 true 894 :=
  at141p4l8batch2Ok.2.1

theorem at141p4l8m7r1 : Cell 141 802 4 8 7 true 1 :=
  at141p4l8batch2Ok.2.2.1

theorem at141p4l8m18r65457 : Cell 141 802 4 8 18 true 65457 :=
  at141p4l8batch2Ok.2.2.2.1

theorem at141p4l8m12r585 : Cell 141 802 4 8 12 true 585 :=
  at141p4l8batch2Ok.2.2.2.2.1

theorem at141p4l8m13r1849 : Cell 141 802 4 8 13 true 1849 :=
  at141p4l8batch2Ok.2.2.2.2.2.1

theorem at141p4l8m11r357 : Cell 141 802 4 8 11 true 357 :=
  at141p4l8batch2Ok.2.2.2.2.2.2.1

theorem at141p4l8m11r373 : Cell 141 802 4 8 11 true 373 :=
  at141p4l8batch2Ok.2.2.2.2.2.2.2.1

theorem at141p4l8m11r131 : Cell 141 802 4 8 11 true 131 :=
  at141p4l8batch2Ok.2.2.2.2.2.2.2.2.1

theorem at141p4l8m7r19 : Cell 141 802 4 8 7 true 19 :=
  at141p4l8batch2Ok.2.2.2.2.2.2.2.2.2.1

theorem at141p4l8m12r43 : Cell 141 802 4 8 12 true 43 :=
  at141p4l8batch2Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at141p4l8m18r65451 : Cell 141 802 4 8 18 true 65451 :=
  at141p4l8batch2Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at141p4l8m12r699 : Cell 141 802 4 8 12 true 699 :=
  at141p4l8batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at141p4l8m12r1015 : Cell 141 802 4 8 12 true 1015 :=
  at141p4l8batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at141p4l8m14r2223 : Cell 141 802 4 8 14 true 2223 :=
  at141p4l8batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at141p4l8a18r65452 : Cell 141 802 4 8 18 false 65452 :=
  (Cell.halves (i := 4) (l := 8) at141p8l9a18r65452 at141p9l9a18r65452)

theorem at141p4l8a18r65453 : Cell 141 802 4 8 18 false 65453 :=
  (Cell.halves (i := 4) (l := 8) at141p8l9a18r65453 at141p9l9a18r65453)

theorem at141p4l8a18r65455 : Cell 141 802 4 8 18 false 65455 :=
  (Cell.halves (i := 4) (l := 8) at141p8l9a18r65455 at141p9l9a18r65455)

theorem at141p4l8m18r65452 : Cell 141 802 4 8 18 true 65452 :=
  (Cell.halves (i := 4) (l := 8) at141p8l9m18r65452 at141p9l9m18r65452)

theorem at141p4l8m18r65454 : Cell 141 802 4 8 18 true 65454 :=
  (Cell.halves (i := 4) (l := 8) at141p8l9m18r65454 at141p9l9m18r65454)

theorem at141p4l8m18r65453 : Cell 141 802 4 8 18 true 65453 :=
  (Cell.halves (i := 4) (l := 8) at141p8l9m18r65453 at141p9l9m18r65453)

theorem at141p4l8m18r65455 : Cell 141 802 4 8 18 true 65455 :=
  (Cell.halves (i := 4) (l := 8) at141p8l9m18r65455 at141p9l9m18r65455)

private def at141p10l9batch0 : List Branch :=
  [⟨17, true, 65456, [], 0x0e68⟩,
   ⟨17, true, 65454, [], 0x0d6a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p10l9batch0Ok : proved 141 802 10 9 at141p10l9batch0 := by
  apply History.verify_sound (p := prefix10p9u141) prefix10p9u141Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at141p10l9m18r65456 : Cell 141 802 10 9 18 true 65456 :=
  at141p10l9batch0Ok.1

theorem at141p10l9m18r65454 : Cell 141 802 10 9 18 true 65454 :=
  at141p10l9batch0Ok.2.1

private def at141p11l9batch0 : List Branch :=
  [⟨17, true, 65456, [], 0x0c6a⟩,
   ⟨17, true, 65454, [], 0x0e68⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p11l9batch0Ok : proved 141 802 11 9 at141p11l9batch0 := by
  apply History.verify_sound (p := prefix11p9u141) prefix11p9u141Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at141p11l9m18r65456 : Cell 141 802 11 9 18 true 65456 :=
  at141p11l9batch0Ok.1

theorem at141p11l9m18r65454 : Cell 141 802 11 9 18 true 65454 :=
  at141p11l9batch0Ok.2.1

end CollatzLocal.Narrow.TwinClaim
end
