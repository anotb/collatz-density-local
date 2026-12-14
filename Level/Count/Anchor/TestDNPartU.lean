module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAX

/-! # The unmarked estimate at binary skip 117 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at117p32l12batch0 : List Branch :=
  [⟨16, true, 32699, [], 0x0c5d12580000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p32l12batch0Ok : proved 117 644 32 12 at117p32l12batch0 := by
  apply History.verify_sound (p := (warm 32 12 117)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p32l12m17r32699 : Cell 117 644 32 12 17 true 32699 :=
  at117p32l12batch0Ok.1

private def at117p33l12batch0 : List Branch :=
  [⟨16, true, 32699, [], 0x0c5c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p33l12batch0Ok : proved 117 644 33 12 at117p33l12batch0 := by
  apply History.verify_sound (p := (warm 33 12 117)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p33l12m17r32699 : Cell 117 644 33 12 17 true 32699 :=
  at117p33l12batch0Ok.1

private def at117p16l11batch0 : List Branch :=
  [⟨16, false, 32700, [], 0x0c5b⟩,
   ⟨16, true, 32700, [], 0x0e5b⟩,
   ⟨16, true, 32698, [], 0x0c5c⟩,
   ⟨16, true, 32697, [], 0x0c5c⟩,
   ⟨16, true, 32701, [], 0x0c5c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p16l11batch0Ok : proved 117 644 16 11 at117p16l11batch0 := by
  apply History.verify_sound (p := prefix16p11u117) prefix16p11u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at117p16l11a17r32700 : Cell 117 644 16 11 17 false 32700 :=
  at117p16l11batch0Ok.1

theorem at117p16l11m17r32700 : Cell 117 644 16 11 17 true 32700 :=
  at117p16l11batch0Ok.2.1

theorem at117p16l11m17r32698 : Cell 117 644 16 11 17 true 32698 :=
  at117p16l11batch0Ok.2.2.1

theorem at117p16l11m17r32697 : Cell 117 644 16 11 17 true 32697 :=
  at117p16l11batch0Ok.2.2.2.1

theorem at117p16l11m17r32701 : Cell 117 644 16 11 17 true 32701 :=
  at117p16l11batch0Ok.2.2.2.2.1

theorem at117p16l11m17r32699 : Cell 117 644 16 11 17 true 32699 :=
  (Cell.halves (i := 16) (l := 11) at117p32l12m17r32699 at117p33l12m17r32699)

private def at117p34l12batch0 : List Branch :=
  [⟨16, true, 32700, [], 0x0c5c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p34l12batch0Ok : proved 117 644 34 12 at117p34l12batch0 := by
  apply History.verify_sound (p := (warm 34 12 117)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p34l12m17r32700 : Cell 117 644 34 12 17 true 32700 :=
  at117p34l12batch0Ok.1

end CollatzLocal.Narrow.TwinClaim
end
