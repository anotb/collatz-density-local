module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixCB
public import Level.Count.Angles.PrefixBL

/-! # The unmarked estimate at binary skip 117 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at117p28l11batch0 : List Branch :=
  [⟨16, false, 32699, [], 0x0b5b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p28l11batch0Ok : proved 117 644 28 11 at117p28l11batch0 := by
  apply History.verify_sound (p := prefix28p11u117) prefix28p11u117Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p28l11a17r32699 : Cell 117 644 28 11 17 false 32699 :=
  at117p28l11batch0Ok.1

private def at117p58l12batch0 : List Branch :=
  [⟨16, false, 32699, [], 0x0b5c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p58l12batch0Ok : proved 117 644 58 12 at117p58l12batch0 := by
  apply History.verify_sound (p := (warm 58 12 117)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p58l12a17r32699 : Cell 117 644 58 12 17 false 32699 :=
  at117p58l12batch0Ok.1

private def at117p59l12batch0 : List Branch :=
  [⟨16, false, 32699, [], 0x0a5e145700001353000012530000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p59l12batch0Ok : proved 117 644 59 12 at117p59l12batch0 := by
  apply History.verify_sound (p := (warm 59 12 117)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p59l12a17r32699 : Cell 117 644 59 12 17 false 32699 :=
  at117p59l12batch0Ok.1

private def at117p14l10batch0 : List Branch :=
  [⟨16, false, 32700, [], 0x0d59⟩,
   ⟨16, true, 32700, [], 0x0f5a⟩,
   ⟨16, true, 32698, [], 0x0c5b⟩,
   ⟨16, true, 32701, [], 0x0d5b⟩,
   ⟨16, true, 32699, [], 0x0d5b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p14l10batch0Ok : proved 117 644 14 10 at117p14l10batch0 := by
  apply History.verify_sound (p := prefix14p10u117) prefix14p10u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at117p14l10a17r32700 : Cell 117 644 14 10 17 false 32700 :=
  at117p14l10batch0Ok.1

theorem at117p14l10m17r32700 : Cell 117 644 14 10 17 true 32700 :=
  at117p14l10batch0Ok.2.1

theorem at117p14l10m17r32698 : Cell 117 644 14 10 17 true 32698 :=
  at117p14l10batch0Ok.2.2.1

theorem at117p14l10m17r32701 : Cell 117 644 14 10 17 true 32701 :=
  at117p14l10batch0Ok.2.2.2.1

theorem at117p14l10m17r32699 : Cell 117 644 14 10 17 true 32699 :=
  at117p14l10batch0Ok.2.2.2.2.1

theorem at117p14l10a17r32699 : Cell 117 644 14 10 17 false 32699 :=
  (Cell.halves (i := 14) (l := 10) at117p28l11a17r32699 (Cell.halves (i := 29) (l := 11) at117p58l12a17r32699 at117p59l12a17r32699))

end CollatzLocal.Narrow.TwinClaim
end
