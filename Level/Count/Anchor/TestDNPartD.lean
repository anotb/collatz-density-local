module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixF
public import Level.Count.Angles.PrefixI

/-! # The unmarked estimate at binary skip 117 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at117p2l12batch0 : List Branch :=
  [⟨16, false, 32696, [], 0x0c5e145a00000c5d00000c5d0000⟩,
   ⟨16, false, 32700, [], 0x0e5c⟩,
   ⟨16, false, 32698, [], 0x0d5d125b0000⟩,
   ⟨16, false, 32697, [], 0x0e5c⟩,
   ⟨16, false, 32701, [], 0x0e5b⟩,
   ⟨16, false, 32699, [], 0x0e5d135c00000e5d0000⟩,
   ⟨13, true, 2112, [], 0x0d55⟩,
   ⟨16, true, 32696, [], 0x0d5c⟩,
   ⟨16, true, 32700, [], 0x0d5e145500001355000012550000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p2l12batch0Ok : proved 117 644 2 12 at117p2l12batch0 := by
  apply History.verify_sound (p := prefix2p12u117) prefix2p12u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at117p2l12a17r32696 : Cell 117 644 2 12 17 false 32696 :=
  at117p2l12batch0Ok.1

theorem at117p2l12a17r32700 : Cell 117 644 2 12 17 false 32700 :=
  at117p2l12batch0Ok.2.1

theorem at117p2l12a17r32698 : Cell 117 644 2 12 17 false 32698 :=
  at117p2l12batch0Ok.2.2.1

theorem at117p2l12a17r32697 : Cell 117 644 2 12 17 false 32697 :=
  at117p2l12batch0Ok.2.2.2.1

theorem at117p2l12a17r32701 : Cell 117 644 2 12 17 false 32701 :=
  at117p2l12batch0Ok.2.2.2.2.1

theorem at117p2l12a17r32699 : Cell 117 644 2 12 17 false 32699 :=
  at117p2l12batch0Ok.2.2.2.2.2.1

theorem at117p2l12m14r2112 : Cell 117 644 2 12 14 true 2112 :=
  at117p2l12batch0Ok.2.2.2.2.2.2.1

theorem at117p2l12m17r32696 : Cell 117 644 2 12 17 true 32696 :=
  at117p2l12batch0Ok.2.2.2.2.2.2.2.1

theorem at117p2l12m17r32700 : Cell 117 644 2 12 17 true 32700 :=
  at117p2l12batch0Ok.2.2.2.2.2.2.2.2.1

private def at117p2l12batch1 : List Branch :=
  [⟨16, true, 32698, [], 0x0c5f155c00000d5e00000e5d00000e5d0000⟩,
   ⟨16, true, 32702, [], 0x0c5c⟩,
   ⟨16, true, 32697, [], 0x0e5c⟩,
   ⟨16, true, 32701, [], 0x0e5c⟩,
   ⟨16, true, 32699, [], 0x0e5d125c0000⟩,
   ⟨16, true, 32695, [], 0x0c5d125a0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p2l12batch1Ok : proved 117 644 2 12 at117p2l12batch1 := by
  apply History.verify_sound (p := prefix2p12u117) prefix2p12u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at117p2l12m17r32698 : Cell 117 644 2 12 17 true 32698 :=
  at117p2l12batch1Ok.1

theorem at117p2l12m17r32702 : Cell 117 644 2 12 17 true 32702 :=
  at117p2l12batch1Ok.2.1

theorem at117p2l12m17r32697 : Cell 117 644 2 12 17 true 32697 :=
  at117p2l12batch1Ok.2.2.1

theorem at117p2l12m17r32701 : Cell 117 644 2 12 17 true 32701 :=
  at117p2l12batch1Ok.2.2.2.1

theorem at117p2l12m17r32699 : Cell 117 644 2 12 17 true 32699 :=
  at117p2l12batch1Ok.2.2.2.2.1

theorem at117p2l12m17r32695 : Cell 117 644 2 12 17 true 32695 :=
  at117p2l12batch1Ok.2.2.2.2.2.1

private def at117p3l12batch0 : List Branch :=
  [⟨16, false, 32696, [], 0x0c5c⟩,
   ⟨16, false, 32700, [], 0x0d5d⟩,
   ⟨16, false, 32698, [], 0x0e5c⟩,
   ⟨16, false, 32697, [], 0x0e5b⟩,
   ⟨16, false, 32701, [], 0x0d5c⟩,
   ⟨16, false, 32699, [], 0x0d5d⟩,
   ⟨13, true, 2112, [], 0x0d55⟩,
   ⟨16, true, 32696, [], 0x0d5c⟩,
   ⟨16, true, 32700, [], 0x0e5c⟩,
   ⟨16, true, 32698, [], 0x0e5d125b0000⟩,
   ⟨16, true, 32702, [], 0x0d5a⟩,
   ⟨16, true, 32697, [], 0x0d5d125a0000⟩,
   ⟨16, true, 32701, [], 0x0d5c⟩,
   ⟨16, true, 32699, [], 0x0d5e145c00000e5d00000e5d0000⟩,
   ⟨16, true, 32695, [], 0x0c5c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p3l12batch0Ok : proved 117 644 3 12 at117p3l12batch0 := by
  apply History.verify_sound (p := prefix3p12u117) prefix3p12u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at117p3l12a17r32696 : Cell 117 644 3 12 17 false 32696 :=
  at117p3l12batch0Ok.1

theorem at117p3l12a17r32700 : Cell 117 644 3 12 17 false 32700 :=
  at117p3l12batch0Ok.2.1

theorem at117p3l12a17r32698 : Cell 117 644 3 12 17 false 32698 :=
  at117p3l12batch0Ok.2.2.1

theorem at117p3l12a17r32697 : Cell 117 644 3 12 17 false 32697 :=
  at117p3l12batch0Ok.2.2.2.1

theorem at117p3l12a17r32701 : Cell 117 644 3 12 17 false 32701 :=
  at117p3l12batch0Ok.2.2.2.2.1

theorem at117p3l12a17r32699 : Cell 117 644 3 12 17 false 32699 :=
  at117p3l12batch0Ok.2.2.2.2.2.1

theorem at117p3l12m14r2112 : Cell 117 644 3 12 14 true 2112 :=
  at117p3l12batch0Ok.2.2.2.2.2.2.1

theorem at117p3l12m17r32696 : Cell 117 644 3 12 17 true 32696 :=
  at117p3l12batch0Ok.2.2.2.2.2.2.2.1

theorem at117p3l12m17r32700 : Cell 117 644 3 12 17 true 32700 :=
  at117p3l12batch0Ok.2.2.2.2.2.2.2.2.1

theorem at117p3l12m17r32698 : Cell 117 644 3 12 17 true 32698 :=
  at117p3l12batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at117p3l12m17r32702 : Cell 117 644 3 12 17 true 32702 :=
  at117p3l12batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at117p3l12m17r32697 : Cell 117 644 3 12 17 true 32697 :=
  at117p3l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at117p3l12m17r32701 : Cell 117 644 3 12 17 true 32701 :=
  at117p3l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at117p3l12m17r32699 : Cell 117 644 3 12 17 true 32699 :=
  at117p3l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at117p3l12m17r32695 : Cell 117 644 3 12 17 true 32695 :=
  at117p3l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
