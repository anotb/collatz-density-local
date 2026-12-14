module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBV
public import Level.Count.Angles.PrefixAK
public import Level.Count.Angles.PrefixBX
public import Level.Count.Angles.PrefixAS

/-! # The unmarked estimate at binary skip 117 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at117p20l12batch0 : List Branch :=
  [⟨16, true, 32700, [], 0x0d5c⟩,
   ⟨16, true, 32698, [], 0x0b5f155a00000c5e00000c5d00000c5d0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p20l12batch0Ok : proved 117 644 20 12 at117p20l12batch0 := by
  apply History.verify_sound (p := prefix20p12u117) prefix20p12u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at117p20l12m17r32700 : Cell 117 644 20 12 17 true 32700 :=
  at117p20l12batch0Ok.1

theorem at117p20l12m17r32698 : Cell 117 644 20 12 17 true 32698 :=
  at117p20l12batch0Ok.2.1

private def at117p21l12batch0 : List Branch :=
  [⟨16, true, 32700, [], 0x0e5b⟩,
   ⟨16, true, 32698, [], 0x0c5d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p21l12batch0Ok : proved 117 644 21 12 at117p21l12batch0 := by
  apply History.verify_sound (p := prefix21p12u117) prefix21p12u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at117p21l12m17r32700 : Cell 117 644 21 12 17 true 32700 :=
  at117p21l12batch0Ok.1

theorem at117p21l12m17r32698 : Cell 117 644 21 12 17 true 32698 :=
  at117p21l12batch0Ok.2.1

private def at117p10l11batch0 : List Branch :=
  [⟨16, false, 32696, [], 0x0b5c⟩,
   ⟨16, false, 32700, [], 0x0c5c⟩,
   ⟨16, false, 32698, [], 0x0c5c⟩,
   ⟨16, false, 16313, [], 0x1155⟩,
   ⟨16, false, 32699, [], 0x0c5c⟩,
   ⟨16, true, 32697, [], 0x0d5b⟩,
   ⟨16, true, 32701, [], 0x0e5b⟩,
   ⟨16, true, 32699, [], 0x0e5c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p10l11batch0Ok : proved 117 644 10 11 at117p10l11batch0 := by
  apply History.verify_sound (p := prefix10p11u117) prefix10p11u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at117p10l11a17r32696 : Cell 117 644 10 11 17 false 32696 :=
  at117p10l11batch0Ok.1

theorem at117p10l11a17r32700 : Cell 117 644 10 11 17 false 32700 :=
  at117p10l11batch0Ok.2.1

theorem at117p10l11a17r32698 : Cell 117 644 10 11 17 false 32698 :=
  at117p10l11batch0Ok.2.2.1

theorem at117p10l11a17r16313 : Cell 117 644 10 11 17 false 16313 :=
  at117p10l11batch0Ok.2.2.2.1

theorem at117p10l11a17r32699 : Cell 117 644 10 11 17 false 32699 :=
  at117p10l11batch0Ok.2.2.2.2.1

theorem at117p10l11m17r32697 : Cell 117 644 10 11 17 true 32697 :=
  at117p10l11batch0Ok.2.2.2.2.2.1

theorem at117p10l11m17r32701 : Cell 117 644 10 11 17 true 32701 :=
  at117p10l11batch0Ok.2.2.2.2.2.2.1

theorem at117p10l11m17r32699 : Cell 117 644 10 11 17 true 32699 :=
  at117p10l11batch0Ok.2.2.2.2.2.2.2.1

theorem at117p10l11m17r32700 : Cell 117 644 10 11 17 true 32700 :=
  (Cell.halves (i := 10) (l := 11) at117p20l12m17r32700 at117p21l12m17r32700)

theorem at117p10l11m17r32698 : Cell 117 644 10 11 17 true 32698 :=
  (Cell.halves (i := 10) (l := 11) at117p20l12m17r32698 at117p21l12m17r32698)

private def at117p22l12batch0 : List Branch :=
  [⟨16, true, 32699, [], 0x0c5e145a00000c5d00000c5d0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p22l12batch0Ok : proved 117 644 22 12 at117p22l12batch0 := by
  apply History.verify_sound (p := prefix22p12u117) prefix22p12u117Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p22l12m17r32699 : Cell 117 644 22 12 17 true 32699 :=
  at117p22l12batch0Ok.1

private def at117p23l12batch0 : List Branch :=
  [⟨16, true, 32699, [], 0x0d5c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p23l12batch0Ok : proved 117 644 23 12 at117p23l12batch0 := by
  apply History.verify_sound (p := prefix23p12u117) prefix23p12u117Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p23l12m17r32699 : Cell 117 644 23 12 17 true 32699 :=
  at117p23l12batch0Ok.1

private def at117p11l11batch0 : List Branch :=
  [⟨16, false, 32696, [], 0x0e59⟩,
   ⟨16, false, 32700, [], 0x0d5b⟩,
   ⟨16, false, 32698, [], 0x0c5b⟩,
   ⟨16, false, 16313, [], 0x0c5c⟩,
   ⟨16, false, 32699, [], 0x0d5b⟩,
   ⟨16, true, 32700, [], 0x0e5c⟩,
   ⟨16, true, 32698, [], 0x0d5c⟩,
   ⟨16, true, 32697, [], 0x0c5c⟩,
   ⟨16, true, 32701, [], 0x0d5c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p11l11batch0Ok : proved 117 644 11 11 at117p11l11batch0 := by
  apply History.verify_sound (p := prefix11p11u117) prefix11p11u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at117p11l11a17r32696 : Cell 117 644 11 11 17 false 32696 :=
  at117p11l11batch0Ok.1

theorem at117p11l11a17r32700 : Cell 117 644 11 11 17 false 32700 :=
  at117p11l11batch0Ok.2.1

theorem at117p11l11a17r32698 : Cell 117 644 11 11 17 false 32698 :=
  at117p11l11batch0Ok.2.2.1

theorem at117p11l11a17r16313 : Cell 117 644 11 11 17 false 16313 :=
  at117p11l11batch0Ok.2.2.2.1

theorem at117p11l11a17r32699 : Cell 117 644 11 11 17 false 32699 :=
  at117p11l11batch0Ok.2.2.2.2.1

theorem at117p11l11m17r32700 : Cell 117 644 11 11 17 true 32700 :=
  at117p11l11batch0Ok.2.2.2.2.2.1

theorem at117p11l11m17r32698 : Cell 117 644 11 11 17 true 32698 :=
  at117p11l11batch0Ok.2.2.2.2.2.2.1

theorem at117p11l11m17r32697 : Cell 117 644 11 11 17 true 32697 :=
  at117p11l11batch0Ok.2.2.2.2.2.2.2.1

theorem at117p11l11m17r32701 : Cell 117 644 11 11 17 true 32701 :=
  at117p11l11batch0Ok.2.2.2.2.2.2.2.2.1

theorem at117p11l11m17r32699 : Cell 117 644 11 11 17 true 32699 :=
  (Cell.halves (i := 11) (l := 11) at117p22l12m17r32699 at117p23l12m17r32699)

end CollatzLocal.Narrow.TwinClaim
end
