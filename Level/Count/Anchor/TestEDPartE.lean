module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixE
public import Level.Count.Angles.PrefixH

/-! # The unmarked estimate at binary skip 133 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at133p2l10batch0 : List Branch :=
  [⟨12, false, 736, [], 0x0d5e⟩,
   ⟨17, false, 65456, [], 0x0d66⟩,
   ⟨17, false, 65460, [], 0x0e65⟩,
   ⟨14, false, 4530, [], 0x0f5e⟩,
   ⟨17, false, 65458, [], 0x0d6713650000⟩,
   ⟨17, false, 65457, [], 0x0e66⟩,
   ⟨17, false, 65461, [], 0x0e64⟩,
   ⟨11, false, 483, [], 0x0c62⟩,
   ⟨17, false, 65459, [], 0x0e66⟩,
   ⟨12, false, 1943, [], 0x0d5e⟩,
   ⟨17, false, 65455, [], 0x0c66⟩,
   ⟨11, true, 448, [], 0x0d5e0c64105e00000f5e00000e5e00000000⟩,
   ⟨17, true, 65456, [], 0x0e65⟩,
   ⟨10, true, 296, [], 0x0b61⟩,
   ⟨17, true, 65460, [], 0x0e67155e0000145e0000135e0000⟩,
   ⟨10, true, 44, [], 0x0c620e5e0e5e00000d5e00000000⟩,
   ⟨12, true, 764, [], 0x0d5e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at133p2l10batch0Ok : proved 133 802 2 10 at133p2l10batch0 := by
  apply History.verify_sound (p := prefix2p10u133) prefix2p10u133Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at133p2l10a13r736 : Cell 133 802 2 10 13 false 736 :=
  at133p2l10batch0Ok.1

theorem at133p2l10a18r65456 : Cell 133 802 2 10 18 false 65456 :=
  at133p2l10batch0Ok.2.1

theorem at133p2l10a18r65460 : Cell 133 802 2 10 18 false 65460 :=
  at133p2l10batch0Ok.2.2.1

theorem at133p2l10a15r4530 : Cell 133 802 2 10 15 false 4530 :=
  at133p2l10batch0Ok.2.2.2.1

theorem at133p2l10a18r65458 : Cell 133 802 2 10 18 false 65458 :=
  at133p2l10batch0Ok.2.2.2.2.1

theorem at133p2l10a18r65457 : Cell 133 802 2 10 18 false 65457 :=
  at133p2l10batch0Ok.2.2.2.2.2.1

theorem at133p2l10a18r65461 : Cell 133 802 2 10 18 false 65461 :=
  at133p2l10batch0Ok.2.2.2.2.2.2.1

theorem at133p2l10a12r483 : Cell 133 802 2 10 12 false 483 :=
  at133p2l10batch0Ok.2.2.2.2.2.2.2.1

theorem at133p2l10a18r65459 : Cell 133 802 2 10 18 false 65459 :=
  at133p2l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at133p2l10a13r1943 : Cell 133 802 2 10 13 false 1943 :=
  at133p2l10batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at133p2l10a18r65455 : Cell 133 802 2 10 18 false 65455 :=
  at133p2l10batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at133p2l10m12r448 : Cell 133 802 2 10 12 true 448 :=
  at133p2l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at133p2l10m18r65456 : Cell 133 802 2 10 18 true 65456 :=
  at133p2l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at133p2l10m11r296 : Cell 133 802 2 10 11 true 296 :=
  at133p2l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at133p2l10m18r65460 : Cell 133 802 2 10 18 true 65460 :=
  at133p2l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at133p2l10m11r44 : Cell 133 802 2 10 11 true 44 :=
  at133p2l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at133p2l10m13r764 : Cell 133 802 2 10 13 true 764 :=
  at133p2l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private def at133p2l10batch1 : List Branch :=
  [⟨17, true, 65458, [], 0x0e67156600000e67000013660000⟩,
   ⟨12, true, 70, [], 0x0d5e⟩,
   ⟨17, true, 65462, [], 0x0c66⟩,
   ⟨13, true, 3574, [], 0x0d5e⟩,
   ⟨11, true, 494, [], 0x0c62⟩,
   ⟨11, true, 17, [], 0x0c5e⟩,
   ⟨17, true, 65457, [], 0x0d68156500000e6700000f660000⟩,
   ⟨12, true, 425, [], 0x0e5e0e5e0000⟩,
   ⟨11, true, 409, [], 0x0c5e⟩,
   ⟨12, true, 389, [], 0x0d5e⟩,
   ⟨17, true, 65461, [], 0x0d66⟩,
   ⟨17, true, 65453, [], 0x0c66⟩,
   ⟨11, true, 109, [], 0x0c62⟩,
   ⟨11, true, 893, [], 0x0d5e0d5e0000⟩,
   ⟨17, true, 65459, [], 0x0e671465000013660000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at133p2l10batch1Ok : proved 133 802 2 10 at133p2l10batch1 := by
  apply History.verify_sound (p := prefix2p10u133) prefix2p10u133Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at133p2l10m18r65458 : Cell 133 802 2 10 18 true 65458 :=
  at133p2l10batch1Ok.1

theorem at133p2l10m13r70 : Cell 133 802 2 10 13 true 70 :=
  at133p2l10batch1Ok.2.1

theorem at133p2l10m18r65462 : Cell 133 802 2 10 18 true 65462 :=
  at133p2l10batch1Ok.2.2.1

theorem at133p2l10m14r3574 : Cell 133 802 2 10 14 true 3574 :=
  at133p2l10batch1Ok.2.2.2.1

theorem at133p2l10m12r494 : Cell 133 802 2 10 12 true 494 :=
  at133p2l10batch1Ok.2.2.2.2.1

theorem at133p2l10m12r17 : Cell 133 802 2 10 12 true 17 :=
  at133p2l10batch1Ok.2.2.2.2.2.1

theorem at133p2l10m18r65457 : Cell 133 802 2 10 18 true 65457 :=
  at133p2l10batch1Ok.2.2.2.2.2.2.1

theorem at133p2l10m13r425 : Cell 133 802 2 10 13 true 425 :=
  at133p2l10batch1Ok.2.2.2.2.2.2.2.1

theorem at133p2l10m12r409 : Cell 133 802 2 10 12 true 409 :=
  at133p2l10batch1Ok.2.2.2.2.2.2.2.2.1

theorem at133p2l10m13r389 : Cell 133 802 2 10 13 true 389 :=
  at133p2l10batch1Ok.2.2.2.2.2.2.2.2.2.1

theorem at133p2l10m18r65461 : Cell 133 802 2 10 18 true 65461 :=
  at133p2l10batch1Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at133p2l10m18r65453 : Cell 133 802 2 10 18 true 65453 :=
  at133p2l10batch1Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at133p2l10m12r109 : Cell 133 802 2 10 12 true 109 :=
  at133p2l10batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at133p2l10m12r893 : Cell 133 802 2 10 12 true 893 :=
  at133p2l10batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at133p2l10m18r65459 : Cell 133 802 2 10 18 true 65459 :=
  at133p2l10batch1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private def at133p2l10batch2 : List Branch :=
  [⟨10, true, 171, [], 0x0c620c610000⟩,
   ⟨11, true, 571, [], 0x0d5e0d5e0000⟩,
   ⟨11, true, 103, [], 0x0d630d5e0000⟩,
   ⟨8, true, 55, [], 0x0d620d5e00000c6100000c620c62000000000b610c620d5e0d5e0000000000000000⟩,
   ⟨17, true, 65455, [], 0x0d66⟩,
   ⟨9, true, 111, [], 0x0b610c620c6100000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at133p2l10batch2Ok : proved 133 802 2 10 at133p2l10batch2 := by
  apply History.verify_sound (p := prefix2p10u133) prefix2p10u133Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at133p2l10m11r171 : Cell 133 802 2 10 11 true 171 :=
  at133p2l10batch2Ok.1

theorem at133p2l10m12r571 : Cell 133 802 2 10 12 true 571 :=
  at133p2l10batch2Ok.2.1

theorem at133p2l10m12r103 : Cell 133 802 2 10 12 true 103 :=
  at133p2l10batch2Ok.2.2.1

theorem at133p2l10m9r55 : Cell 133 802 2 10 9 true 55 :=
  at133p2l10batch2Ok.2.2.2.1

theorem at133p2l10m18r65455 : Cell 133 802 2 10 18 true 65455 :=
  at133p2l10batch2Ok.2.2.2.2.1

theorem at133p2l10m10r111 : Cell 133 802 2 10 10 true 111 :=
  at133p2l10batch2Ok.2.2.2.2.2.1

private def at133p3l10batch0 : List Branch :=
  [⟨12, false, 736, [], 0x0d5e⟩,
   ⟨17, false, 65456, [], 0x0d65⟩,
   ⟨17, false, 65460, [], 0x0d66⟩,
   ⟨14, false, 4530, [], 0x0e5e⟩,
   ⟨17, false, 65458, [], 0x0d66⟩,
   ⟨17, false, 65457, [], 0x0d65⟩,
   ⟨17, false, 65461, [], 0x0c66⟩,
   ⟨11, false, 483, [], 0x0c5e⟩,
   ⟨17, false, 65459, [], 0x0e65⟩,
   ⟨12, false, 1943, [], 0x0d5e⟩,
   ⟨17, false, 65455, [], 0x0c65⟩,
   ⟨11, true, 448, [], 0x0c62⟩,
   ⟨17, true, 65456, [], 0x0e65⟩,
   ⟨10, true, 296, [], 0x0c620c5e0000⟩,
   ⟨17, true, 65460, [], 0x0e66⟩,
   ⟨10, true, 44, [], 0x0c610c620000⟩,
   ⟨12, true, 764, [], 0x0d5e⟩,
   ⟨17, true, 65458, [], 0x0e67146500000f660000⟩,
   ⟨12, true, 70, [], 0x0d5e⟩,
   ⟨17, true, 65462, [], 0x0d64⟩,
   ⟨13, true, 3574, [], 0x0d5e⟩,
   ⟨11, true, 494, [], 0x0d5e0d5e0000⟩,
   ⟨11, true, 17, [], 0x0c5e⟩,
   ⟨17, true, 65457, [], 0x0e66⟩,
   ⟨12, true, 425, [], 0x0d5e⟩,
   ⟨11, true, 409, [], 0x0c5e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at133p3l10batch0Ok : proved 133 802 3 10 at133p3l10batch0 := by
  apply History.verify_sound (p := prefix3p10u133) prefix3p10u133Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at133p3l10a13r736 : Cell 133 802 3 10 13 false 736 :=
  at133p3l10batch0Ok.1

theorem at133p3l10a18r65456 : Cell 133 802 3 10 18 false 65456 :=
  at133p3l10batch0Ok.2.1

theorem at133p3l10a18r65460 : Cell 133 802 3 10 18 false 65460 :=
  at133p3l10batch0Ok.2.2.1

theorem at133p3l10a15r4530 : Cell 133 802 3 10 15 false 4530 :=
  at133p3l10batch0Ok.2.2.2.1

theorem at133p3l10a18r65458 : Cell 133 802 3 10 18 false 65458 :=
  at133p3l10batch0Ok.2.2.2.2.1

theorem at133p3l10a18r65457 : Cell 133 802 3 10 18 false 65457 :=
  at133p3l10batch0Ok.2.2.2.2.2.1

theorem at133p3l10a18r65461 : Cell 133 802 3 10 18 false 65461 :=
  at133p3l10batch0Ok.2.2.2.2.2.2.1

theorem at133p3l10a12r483 : Cell 133 802 3 10 12 false 483 :=
  at133p3l10batch0Ok.2.2.2.2.2.2.2.1

theorem at133p3l10a18r65459 : Cell 133 802 3 10 18 false 65459 :=
  at133p3l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at133p3l10a13r1943 : Cell 133 802 3 10 13 false 1943 :=
  at133p3l10batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at133p3l10a18r65455 : Cell 133 802 3 10 18 false 65455 :=
  at133p3l10batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at133p3l10m12r448 : Cell 133 802 3 10 12 true 448 :=
  at133p3l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at133p3l10m18r65456 : Cell 133 802 3 10 18 true 65456 :=
  at133p3l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at133p3l10m11r296 : Cell 133 802 3 10 11 true 296 :=
  at133p3l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at133p3l10m18r65460 : Cell 133 802 3 10 18 true 65460 :=
  at133p3l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at133p3l10m11r44 : Cell 133 802 3 10 11 true 44 :=
  at133p3l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at133p3l10m13r764 : Cell 133 802 3 10 13 true 764 :=
  at133p3l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at133p3l10m18r65458 : Cell 133 802 3 10 18 true 65458 :=
  at133p3l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at133p3l10m13r70 : Cell 133 802 3 10 13 true 70 :=
  at133p3l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at133p3l10m18r65462 : Cell 133 802 3 10 18 true 65462 :=
  at133p3l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at133p3l10m14r3574 : Cell 133 802 3 10 14 true 3574 :=
  at133p3l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at133p3l10m12r494 : Cell 133 802 3 10 12 true 494 :=
  at133p3l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at133p3l10m12r17 : Cell 133 802 3 10 12 true 17 :=
  at133p3l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at133p3l10m18r65457 : Cell 133 802 3 10 18 true 65457 :=
  at133p3l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at133p3l10m13r425 : Cell 133 802 3 10 13 true 425 :=
  at133p3l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at133p3l10m12r409 : Cell 133 802 3 10 12 true 409 :=
  at133p3l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private def at133p3l10batch1 : List Branch :=
  [⟨12, true, 389, [], 0x0d5e⟩,
   ⟨17, true, 65461, [], 0x0d66135e0000⟩,
   ⟨17, true, 65453, [], 0x0d63⟩,
   ⟨11, true, 109, [], 0x0d620d5e0000⟩,
   ⟨11, true, 893, [], 0x0c5e⟩,
   ⟨17, true, 65459, [], 0x0f66⟩,
   ⟨10, true, 171, [], 0x0d5e0e5e0e5e000000000c620000⟩,
   ⟨11, true, 571, [], 0x0c5e⟩,
   ⟨11, true, 103, [], 0x0c62⟩,
   ⟨8, true, 55, [], 0x0c630e5e00000d5e00000c6200000c610c62000000000b610b6200000000⟩,
   ⟨17, true, 65455, [], 0x0e64⟩,
   ⟨9, true, 111, [], 0x0b610d5e0d5e00000c6200000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at133p3l10batch1Ok : proved 133 802 3 10 at133p3l10batch1 := by
  apply History.verify_sound (p := prefix3p10u133) prefix3p10u133Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at133p3l10m13r389 : Cell 133 802 3 10 13 true 389 :=
  at133p3l10batch1Ok.1

theorem at133p3l10m18r65461 : Cell 133 802 3 10 18 true 65461 :=
  at133p3l10batch1Ok.2.1

theorem at133p3l10m18r65453 : Cell 133 802 3 10 18 true 65453 :=
  at133p3l10batch1Ok.2.2.1

theorem at133p3l10m12r109 : Cell 133 802 3 10 12 true 109 :=
  at133p3l10batch1Ok.2.2.2.1

theorem at133p3l10m12r893 : Cell 133 802 3 10 12 true 893 :=
  at133p3l10batch1Ok.2.2.2.2.1

theorem at133p3l10m18r65459 : Cell 133 802 3 10 18 true 65459 :=
  at133p3l10batch1Ok.2.2.2.2.2.1

theorem at133p3l10m11r171 : Cell 133 802 3 10 11 true 171 :=
  at133p3l10batch1Ok.2.2.2.2.2.2.1

theorem at133p3l10m12r571 : Cell 133 802 3 10 12 true 571 :=
  at133p3l10batch1Ok.2.2.2.2.2.2.2.1

theorem at133p3l10m12r103 : Cell 133 802 3 10 12 true 103 :=
  at133p3l10batch1Ok.2.2.2.2.2.2.2.2.1

theorem at133p3l10m9r55 : Cell 133 802 3 10 9 true 55 :=
  at133p3l10batch1Ok.2.2.2.2.2.2.2.2.2.1

theorem at133p3l10m18r65455 : Cell 133 802 3 10 18 true 65455 :=
  at133p3l10batch1Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at133p3l10m10r111 : Cell 133 802 3 10 10 true 111 :=
  at133p3l10batch1Ok.2.2.2.2.2.2.2.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
