module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixO
public import Level.Count.Anchor.TestELPartN

/-! # The unmarked estimate at binary skip 141 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at141p5l8batch0 : List Branch :=
  [⟨17, false, 65456, [], 0x0d69⟩,
   ⟨11, false, 496, [], 0x0d610d620000⟩,
   ⟨6, false, 8, [], 0x0c660c6300000b6500000b650b65000000000d650d6600000c6600000c660c64000000000b650b650000000000000b650b6500000b640b65000000000b610b6400000b650b610000000000000000⟩,
   ⟨17, false, 65452, [], 0x0c69⟩,
   ⟨17, false, 65458, [], 0x0b6a⟩,
   ⟨6, false, 10, [], 0x0c630c6600000b6500000b650b65000000000c670e6500000d6700000c6600000c660c64000000000b640b650000000000000b650b6500000b650b64000000000b610b6500000a65000000000000⟩,
   ⟨6, false, 14, [], 0x0b650b6500000b650c660e610e6100000d6100000000000000000c6a126700000d690000106100000f6100000e6400000d6600000c6600000b6500000b640b650000000000000b650b6400000b630b65000000000a650b650b640000000000000000⟩,
   ⟨12, false, 1809, [], 0x0d61⟩,
   ⟨17, false, 65457, [], 0x0c69⟩,
   ⟨5, false, 9, [], 0x0b650b6400000a6500000c660c6500000c630c66000000000b640b650000000000000a640b650b64000000000a650b650b6100000000000000000b650b6500000b650c610c660000000000000c660c6500000c660c64000000000b650c650c6400000000000000000b630b6500000b640b65000000000b610b6500000a650000000000000000⟩,
   ⟨10, false, 37, [], 0x0b65⟩,
   ⟨10, false, 53, [], 0x0c610c610000⟩,
   ⟨17, false, 65453, [], 0x0c69⟩,
   ⟨10, false, 157, [], 0x0b65⟩,
   ⟨10, false, 189, [], 0x0c620c660000⟩,
   ⟨6, false, 11, [], 0x0b640b6500000b650c660c630000000000000d670d6600000c6500000b6500000b650c660c6400000000000000000b650b6500000b650b64000000000a650b650c610c6100000000000000000000⟩,
   ⟨17, false, 65455, [], 0x0f68⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p5l8batch0Ok : proved 141 802 5 8 at141p5l8batch0 := by
  apply History.verify_sound (p := prefix5p8u141) prefix5p8u141Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at141p5l8a18r65456 : Cell 141 802 5 8 18 false 65456 :=
  at141p5l8batch0Ok.1

theorem at141p5l8a12r496 : Cell 141 802 5 8 12 false 496 :=
  at141p5l8batch0Ok.2.1

theorem at141p5l8a7r8 : Cell 141 802 5 8 7 false 8 :=
  at141p5l8batch0Ok.2.2.1

theorem at141p5l8a18r65452 : Cell 141 802 5 8 18 false 65452 :=
  at141p5l8batch0Ok.2.2.2.1

theorem at141p5l8a18r65458 : Cell 141 802 5 8 18 false 65458 :=
  at141p5l8batch0Ok.2.2.2.2.1

theorem at141p5l8a7r10 : Cell 141 802 5 8 7 false 10 :=
  at141p5l8batch0Ok.2.2.2.2.2.1

theorem at141p5l8a7r14 : Cell 141 802 5 8 7 false 14 :=
  at141p5l8batch0Ok.2.2.2.2.2.2.1

theorem at141p5l8a13r1809 : Cell 141 802 5 8 13 false 1809 :=
  at141p5l8batch0Ok.2.2.2.2.2.2.2.1

theorem at141p5l8a18r65457 : Cell 141 802 5 8 18 false 65457 :=
  at141p5l8batch0Ok.2.2.2.2.2.2.2.2.1

theorem at141p5l8a6r9 : Cell 141 802 5 8 6 false 9 :=
  at141p5l8batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at141p5l8a11r37 : Cell 141 802 5 8 11 false 37 :=
  at141p5l8batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at141p5l8a11r53 : Cell 141 802 5 8 11 false 53 :=
  at141p5l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at141p5l8a18r65453 : Cell 141 802 5 8 18 false 65453 :=
  at141p5l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at141p5l8a11r157 : Cell 141 802 5 8 11 false 157 :=
  at141p5l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at141p5l8a11r189 : Cell 141 802 5 8 11 false 189 :=
  at141p5l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at141p5l8a7r11 : Cell 141 802 5 8 7 false 11 :=
  at141p5l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at141p5l8a18r65455 : Cell 141 802 5 8 18 false 65455 :=
  at141p5l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private def at141p5l8batch1 : List Branch :=
  [⟨5, true, 0, [(18, 65456)], 0x0c660c6400000b6500000b630b650000000000011261000011610000106100000f6100000e6500000d6600000c6500000c660c64000000000b650b650000000000000a650c610c6100000b65000000000a650b650b6400000000000000000a650b650c610c660000000000000b640b6500000b640b650000000000000c660c6400000b6500000b650b63000000000b650b6500000c640c6600000b6500000000000000000000⟩,
   ⟨10, true, 360, [], 0x0c620c660000⟩,
   ⟨10, true, 152, [], 0x0b61⟩,
   ⟨12, true, 164, [], 0x0d61⟩,
   ⟨8, true, 100, [], 0x0b640b6500000b650c610d610d610000000000000000⟩,
   ⟨9, true, 148, [], 0x0b650b620000⟩,
   ⟨10, true, 300, [], 0x0b65⟩,
   ⟨17, true, 65452, [], 0x0c6a⟩,
   ⟨5, true, 2, [], 0x0c660c6500000b6500000b650c640c660000000000000e670e6100000d6600000c6400000c650c66000000000b650b650000000000000a640b640b65000000000a650b650b6300000000000000000b640b6500000b650b65000000000b650c630c61000000000b640b650000000000000b650b6500000b650b64000000000c610c6100000b6500000b640b6500000000000000000000⟩,
   ⟨10, true, 218, [], 0x0b62⟩,
   ⟨5, true, 6, [], 0x0c610c6600000c620c65000000000b650b64000000000c640c6600000b6500000b650b650000000000000a640b640b65000000000a650b650b6300000000000000000b650b6400000b650b65000000000c660d660e610e610000000000000c660c65000000000b650b640000000000000b650b6500000a6400000b650c630c66000000000b650b6400000000000000000000⟩,
   ⟨11, true, 894, [], 0x0c61⟩,
   ⟨6, true, 1, [], 0x0b630b6500000b650b65000000000b650b6500000b650b640000000000000c650c6600000b6400000c610c6100000b65000000000b650b6500000c640c6600000b650000000000000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p5l8batch1Ok : proved 141 802 5 8 at141p5l8batch1 := by
  apply History.verify_sound (p := prefix5p8u141) prefix5p8u141Eq
  · decide +kernel
  · exact ⟨⟨(Cell.halves (i := 5) (l := 8) at141p10l9m18r65456 at141p11l9m18r65456), True.intro⟩, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at141p5l8m6r0 : Cell 141 802 5 8 6 true 0 :=
  at141p5l8batch1Ok.1

theorem at141p5l8m11r360 : Cell 141 802 5 8 11 true 360 :=
  at141p5l8batch1Ok.2.1

theorem at141p5l8m11r152 : Cell 141 802 5 8 11 true 152 :=
  at141p5l8batch1Ok.2.2.1

theorem at141p5l8m13r164 : Cell 141 802 5 8 13 true 164 :=
  at141p5l8batch1Ok.2.2.2.1

theorem at141p5l8m9r100 : Cell 141 802 5 8 9 true 100 :=
  at141p5l8batch1Ok.2.2.2.2.1

theorem at141p5l8m10r148 : Cell 141 802 5 8 10 true 148 :=
  at141p5l8batch1Ok.2.2.2.2.2.1

theorem at141p5l8m11r300 : Cell 141 802 5 8 11 true 300 :=
  at141p5l8batch1Ok.2.2.2.2.2.2.1

theorem at141p5l8m18r65452 : Cell 141 802 5 8 18 true 65452 :=
  at141p5l8batch1Ok.2.2.2.2.2.2.2.1

theorem at141p5l8m6r2 : Cell 141 802 5 8 6 true 2 :=
  at141p5l8batch1Ok.2.2.2.2.2.2.2.2.1

theorem at141p5l8m11r218 : Cell 141 802 5 8 11 true 218 :=
  at141p5l8batch1Ok.2.2.2.2.2.2.2.2.2.1

theorem at141p5l8m6r6 : Cell 141 802 5 8 6 true 6 :=
  at141p5l8batch1Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at141p5l8m12r894 : Cell 141 802 5 8 12 true 894 :=
  at141p5l8batch1Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at141p5l8m7r1 : Cell 141 802 5 8 7 true 1 :=
  at141p5l8batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

private def at141p5l8batch2 : List Branch :=
  [⟨17, true, 65457, [], 0x0e69⟩,
   ⟨11, true, 585, [], 0x0c61⟩,
   ⟨12, true, 1849, [], 0x0d61⟩,
   ⟨10, true, 357, [], 0x0b65⟩,
   ⟨10, true, 373, [], 0x0b65⟩,
   ⟨17, true, 65453, [], 0x0d6a⟩,
   ⟨10, true, 131, [], 0x0b65⟩,
   ⟨6, true, 19, [], 0x0c660d610d67000000000b6500000b650b65000000000d670e6100000d6100000c6400000c660c65000000000b650b640000000000000a640b650b65000000000b630b6500000b650b640000000000000000⟩,
   ⟨11, true, 43, [], 0x0c62⟩,
   ⟨17, true, 65451, [], 0x0c6a⟩,
   ⟨11, true, 699, [], 0x0d610d610000⟩,
   ⟨11, true, 1015, [], 0x0c61⟩,
   ⟨13, true, 2223, [], 0x0d61⟩,
   ⟨17, true, 65455, [], 0x0f6a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at141p5l8batch2Ok : proved 141 802 5 8 at141p5l8batch2 := by
  apply History.verify_sound (p := prefix5p8u141) prefix5p8u141Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at141p5l8m18r65457 : Cell 141 802 5 8 18 true 65457 :=
  at141p5l8batch2Ok.1

theorem at141p5l8m12r585 : Cell 141 802 5 8 12 true 585 :=
  at141p5l8batch2Ok.2.1

theorem at141p5l8m13r1849 : Cell 141 802 5 8 13 true 1849 :=
  at141p5l8batch2Ok.2.2.1

theorem at141p5l8m11r357 : Cell 141 802 5 8 11 true 357 :=
  at141p5l8batch2Ok.2.2.2.1

theorem at141p5l8m11r373 : Cell 141 802 5 8 11 true 373 :=
  at141p5l8batch2Ok.2.2.2.2.1

theorem at141p5l8m18r65453 : Cell 141 802 5 8 18 true 65453 :=
  at141p5l8batch2Ok.2.2.2.2.2.1

theorem at141p5l8m11r131 : Cell 141 802 5 8 11 true 131 :=
  at141p5l8batch2Ok.2.2.2.2.2.2.1

theorem at141p5l8m7r19 : Cell 141 802 5 8 7 true 19 :=
  at141p5l8batch2Ok.2.2.2.2.2.2.2.1

theorem at141p5l8m12r43 : Cell 141 802 5 8 12 true 43 :=
  at141p5l8batch2Ok.2.2.2.2.2.2.2.2.1

theorem at141p5l8m18r65451 : Cell 141 802 5 8 18 true 65451 :=
  at141p5l8batch2Ok.2.2.2.2.2.2.2.2.2.1

theorem at141p5l8m12r699 : Cell 141 802 5 8 12 true 699 :=
  at141p5l8batch2Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at141p5l8m12r1015 : Cell 141 802 5 8 12 true 1015 :=
  at141p5l8batch2Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at141p5l8m14r2223 : Cell 141 802 5 8 14 true 2223 :=
  at141p5l8batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at141p5l8m18r65455 : Cell 141 802 5 8 18 true 65455 :=
  at141p5l8batch2Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at141p5l8m18r65454 : Cell 141 802 5 8 18 true 65454 :=
  (Cell.halves (i := 5) (l := 8) at141p10l9m18r65454 at141p11l9m18r65454)

end CollatzLocal.Narrow.TwinClaim
end
