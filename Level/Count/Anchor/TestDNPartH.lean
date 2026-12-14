module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixW
public import Level.Count.Angles.PrefixAB

/-! # The unmarked estimate at binary skip 117 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at117p6l12batch0 : List Branch :=
  [⟨16, false, 32700, [], 0x0d5c⟩,
   ⟨16, false, 32698, [], 0x0e5b⟩,
   ⟨16, false, 32697, [], 0x0c5e145900000c5e00000c5d0000⟩,
   ⟨16, false, 32699, [], 0x0d5c⟩,
   ⟨16, true, 32700, [], 0x0e5c⟩,
   ⟨16, true, 32698, [], 0x0e5c⟩,
   ⟨16, true, 32697, [], 0x0e5b⟩,
   ⟨16, true, 32699, [], 0x0e5c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p6l12batch0Ok : proved 117 644 6 12 at117p6l12batch0 := by
  apply History.verify_sound (p := prefix6p12u117) prefix6p12u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at117p6l12a17r32700 : Cell 117 644 6 12 17 false 32700 :=
  at117p6l12batch0Ok.1

theorem at117p6l12a17r32698 : Cell 117 644 6 12 17 false 32698 :=
  at117p6l12batch0Ok.2.1

theorem at117p6l12a17r32697 : Cell 117 644 6 12 17 false 32697 :=
  at117p6l12batch0Ok.2.2.1

theorem at117p6l12a17r32699 : Cell 117 644 6 12 17 false 32699 :=
  at117p6l12batch0Ok.2.2.2.1

theorem at117p6l12m17r32700 : Cell 117 644 6 12 17 true 32700 :=
  at117p6l12batch0Ok.2.2.2.2.1

theorem at117p6l12m17r32698 : Cell 117 644 6 12 17 true 32698 :=
  at117p6l12batch0Ok.2.2.2.2.2.1

theorem at117p6l12m17r32697 : Cell 117 644 6 12 17 true 32697 :=
  at117p6l12batch0Ok.2.2.2.2.2.2.1

theorem at117p6l12m17r32699 : Cell 117 644 6 12 17 true 32699 :=
  at117p6l12batch0Ok.2.2.2.2.2.2.2.1

private def at117p7l12batch0 : List Branch :=
  [⟨16, false, 32700, [], 0x0d5c⟩,
   ⟨16, false, 32698, [], 0x0d5c⟩,
   ⟨16, false, 32697, [], 0x0c5c⟩,
   ⟨16, false, 32699, [], 0x0d5c⟩,
   ⟨16, true, 32700, [], 0x0e5c⟩,
   ⟨16, true, 32698, [], 0x0c5e145b00000c5e00000d5d0000⟩,
   ⟨16, true, 32697, [], 0x0c5d⟩,
   ⟨16, true, 32699, [], 0x0e5c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p7l12batch0Ok : proved 117 644 7 12 at117p7l12batch0 := by
  apply History.verify_sound (p := prefix7p12u117) prefix7p12u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at117p7l12a17r32700 : Cell 117 644 7 12 17 false 32700 :=
  at117p7l12batch0Ok.1

theorem at117p7l12a17r32698 : Cell 117 644 7 12 17 false 32698 :=
  at117p7l12batch0Ok.2.1

theorem at117p7l12a17r32697 : Cell 117 644 7 12 17 false 32697 :=
  at117p7l12batch0Ok.2.2.1

theorem at117p7l12a17r32699 : Cell 117 644 7 12 17 false 32699 :=
  at117p7l12batch0Ok.2.2.2.1

theorem at117p7l12m17r32700 : Cell 117 644 7 12 17 true 32700 :=
  at117p7l12batch0Ok.2.2.2.2.1

theorem at117p7l12m17r32698 : Cell 117 644 7 12 17 true 32698 :=
  at117p7l12batch0Ok.2.2.2.2.2.1

theorem at117p7l12m17r32697 : Cell 117 644 7 12 17 true 32697 :=
  at117p7l12batch0Ok.2.2.2.2.2.2.1

theorem at117p7l12m17r32699 : Cell 117 644 7 12 17 true 32699 :=
  at117p7l12batch0Ok.2.2.2.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
