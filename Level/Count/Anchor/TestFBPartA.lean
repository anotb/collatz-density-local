module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixCR
public import Level.Count.Angles.PrefixA

/-! # The unmarked estimate at binary skip 157 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at157p0l11batch0 : List Branch :=
  [⟨11, false, 524, [], 0x0c72⟩,
   ⟨13, false, 3169, [], 0x0e6f⟩,
   ⟨12, false, 1019, [], 0x0d6f⟩,
   ⟨10, true, 308, [], 0x0c710c720000⟩,
   ⟨8, true, 90, [], 0x0c710d720d6f000000000d6f0d6f00000c72000000000d6f0d7300000d720d72000000000c720d720d6f0000000000000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p0l11batch0Ok : proved 157 802 0 11 at157p0l11batch0 := by
  apply History.verify_sound (p := prefix0p11u157) prefix0p11u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at157p0l11a12r524 : Cell 157 802 0 11 12 false 524 :=
  at157p0l11batch0Ok.1

theorem at157p0l11a14r3169 : Cell 157 802 0 11 14 false 3169 :=
  at157p0l11batch0Ok.2.1

theorem at157p0l11a13r1019 : Cell 157 802 0 11 13 false 1019 :=
  at157p0l11batch0Ok.2.2.1

theorem at157p0l11m11r308 : Cell 157 802 0 11 11 true 308 :=
  at157p0l11batch0Ok.2.2.2.1

theorem at157p0l11m9r90 : Cell 157 802 0 11 9 true 90 :=
  at157p0l11batch0Ok.2.2.2.2.1

private def at157p0l11batch1 : List Branch :=
  [⟨7, true, 38, [], 0x0d710d7200000d720d73000000000c720d730d700000000000000c720c7100000d720d7200000d730d6f00000000000000000d7d1e7a00000e7c00000e7c00001b7b00001a7a000019790000187a000017770000166f0000156f0000146f0000136f0000126f0000116f0000106f00000f7400000e7100000d7200000d720d73000000000d720d7200000d730d710000000000000d730d7200000d6f0d71000000000d6f0d7300000d6f0e6f0e6f000000000000000000000000⟩,
   ⟨10, true, 118, [], 0x0c720d710d7300000000⟩,
   ⟨12, true, 409, [], 0x0d72⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p0l11batch1Ok : proved 157 802 0 11 at157p0l11batch1 := by
  apply History.verify_sound (p := prefix0p11u157) prefix0p11u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at157p0l11m8r38 : Cell 157 802 0 11 8 true 38 :=
  at157p0l11batch1Ok.1

theorem at157p0l11m11r118 : Cell 157 802 0 11 11 true 118 :=
  at157p0l11batch1Ok.2.1

theorem at157p0l11m13r409 : Cell 157 802 0 11 13 true 409 :=
  at157p0l11batch1Ok.2.2.1

private def at157p0l11batch2 : List Branch :=
  [⟨9, true, 117, [], 0x0c710c7200000d6f0d6f00000c7200000000⟩,
   ⟨10, true, 115, [], 0x0c710c720000⟩,
   ⟨12, true, 279, [], 0x0d6f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p0l11batch2Ok : proved 157 802 0 11 at157p0l11batch2 := by
  apply History.verify_sound (p := prefix0p11u157) prefix0p11u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at157p0l11m10r117 : Cell 157 802 0 11 10 true 117 :=
  at157p0l11batch2Ok.1

theorem at157p0l11m11r115 : Cell 157 802 0 11 11 true 115 :=
  at157p0l11batch2Ok.2.1

theorem at157p0l11m13r279 : Cell 157 802 0 11 13 true 279 :=
  at157p0l11batch2Ok.2.2.1

private def at157p1l11batch0 : List Branch :=
  [⟨11, false, 524, [], 0x0d6e0d6e0000⟩,
   ⟨13, false, 3169, [], 0x0e6e⟩,
   ⟨12, false, 1019, [], 0x0d6e⟩,
   ⟨10, true, 308, [], 0x0c720c6e0000⟩,
   ⟨8, true, 90, [], 0x0c720d700d6e000000000c720c71000000000c720d710d73000000000c710e6e0e6e00000d6e0000000000000000⟩,
   ⟨7, true, 38, [], 0x0c720d6e0d72000000000c710c72000000000c700c7200000c710c720000000000000e7b1a790000197a000018780000176e0000166e0000156e0000146e0000136e0000126e0000116e0000106e00000f6e00000e7300000d7200000d710d72000000000d6e0d7300000c72000000000c710c7200000c710c720000000000000000⟩,
   ⟨10, true, 118, [], 0x0c6f0c720000⟩,
   ⟨12, true, 409, [], 0x0d6e⟩,
   ⟨9, true, 117, [], 0x0c6e0d6e0d6e000000000c720c7100000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p1l11batch0Ok : proved 157 802 1 11 at157p1l11batch0 := by
  apply History.verify_sound (p := prefix1p11u157) prefix1p11u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at157p1l11a12r524 : Cell 157 802 1 11 12 false 524 :=
  at157p1l11batch0Ok.1

theorem at157p1l11a14r3169 : Cell 157 802 1 11 14 false 3169 :=
  at157p1l11batch0Ok.2.1

theorem at157p1l11a13r1019 : Cell 157 802 1 11 13 false 1019 :=
  at157p1l11batch0Ok.2.2.1

theorem at157p1l11m11r308 : Cell 157 802 1 11 11 true 308 :=
  at157p1l11batch0Ok.2.2.2.1

theorem at157p1l11m9r90 : Cell 157 802 1 11 9 true 90 :=
  at157p1l11batch0Ok.2.2.2.2.1

theorem at157p1l11m8r38 : Cell 157 802 1 11 8 true 38 :=
  at157p1l11batch0Ok.2.2.2.2.2.1

theorem at157p1l11m11r118 : Cell 157 802 1 11 11 true 118 :=
  at157p1l11batch0Ok.2.2.2.2.2.2.1

theorem at157p1l11m13r409 : Cell 157 802 1 11 13 true 409 :=
  at157p1l11batch0Ok.2.2.2.2.2.2.2.1

theorem at157p1l11m10r117 : Cell 157 802 1 11 10 true 117 :=
  at157p1l11batch0Ok.2.2.2.2.2.2.2.2.1

private def at157p1l11batch1 : List Branch :=
  [⟨10, true, 115, [], 0x0c6e0d6e0d6e00000000⟩,
   ⟨12, true, 279, [], 0x0d6e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p1l11batch1Ok : proved 157 802 1 11 at157p1l11batch1 := by
  apply History.verify_sound (p := prefix1p11u157) prefix1p11u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at157p1l11m11r115 : Cell 157 802 1 11 11 true 115 :=
  at157p1l11batch1Ok.1

theorem at157p1l11m13r279 : Cell 157 802 1 11 13 true 279 :=
  at157p1l11batch1Ok.2.1

end CollatzLocal.Narrow.TwinClaim
end
