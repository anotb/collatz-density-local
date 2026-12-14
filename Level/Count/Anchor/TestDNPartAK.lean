module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixCH
public import Level.Count.Angles.PrefixCI
public import Level.Count.Angles.PrefixAN
public import Level.Count.Angles.PrefixBW
public import Level.Count.Angles.PrefixBY
public import Level.Count.Angles.PrefixAQ

/-! # The unmarked estimate at binary skip 117 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at117p20l10batch0 : List Branch :=
  [⟨16, false, 32700, [], 0x0b5b⟩,
   ⟨16, true, 32700, [], 0x0c5b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p20l10batch0Ok : proved 117 644 20 10 at117p20l10batch0 := by
  apply History.verify_sound (p := prefix20p10u117) prefix20p10u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at117p20l10a17r32700 : Cell 117 644 20 10 17 false 32700 :=
  at117p20l10batch0Ok.1

theorem at117p20l10m17r32700 : Cell 117 644 20 10 17 true 32700 :=
  at117p20l10batch0Ok.2.1

private def at117p21l10batch0 : List Branch :=
  [⟨16, false, 32700, [], 0x0c58⟩,
   ⟨16, true, 32700, [], 0x0d5a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p21l10batch0Ok : proved 117 644 21 10 at117p21l10batch0 := by
  apply History.verify_sound (p := prefix21p10u117) prefix21p10u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at117p21l10a17r32700 : Cell 117 644 21 10 17 false 32700 :=
  at117p21l10batch0Ok.1

theorem at117p21l10m17r32700 : Cell 117 644 21 10 17 true 32700 :=
  at117p21l10batch0Ok.2.1

private def at117p10l9batch0 : List Branch :=
  [⟨16, false, 32698, [], 0x0c59⟩,
   ⟨16, false, 32701, [], 0x0c5a⟩,
   ⟨16, false, 32699, [], 0x0c5a⟩,
   ⟨16, true, 32698, [], 0x0d5a⟩,
   ⟨16, true, 32702, [], 0x0d5a⟩,
   ⟨16, true, 32697, [], 0x0e59⟩,
   ⟨16, true, 32701, [], 0x0e5a⟩,
   ⟨16, true, 32699, [], 0x0e5a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p10l9batch0Ok : proved 117 644 10 9 at117p10l9batch0 := by
  apply History.verify_sound (p := prefix10p9u117) prefix10p9u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at117p10l9a17r32698 : Cell 117 644 10 9 17 false 32698 :=
  at117p10l9batch0Ok.1

theorem at117p10l9a17r32701 : Cell 117 644 10 9 17 false 32701 :=
  at117p10l9batch0Ok.2.1

theorem at117p10l9a17r32699 : Cell 117 644 10 9 17 false 32699 :=
  at117p10l9batch0Ok.2.2.1

theorem at117p10l9m17r32698 : Cell 117 644 10 9 17 true 32698 :=
  at117p10l9batch0Ok.2.2.2.1

theorem at117p10l9m17r32702 : Cell 117 644 10 9 17 true 32702 :=
  at117p10l9batch0Ok.2.2.2.2.1

theorem at117p10l9m17r32697 : Cell 117 644 10 9 17 true 32697 :=
  at117p10l9batch0Ok.2.2.2.2.2.1

theorem at117p10l9m17r32701 : Cell 117 644 10 9 17 true 32701 :=
  at117p10l9batch0Ok.2.2.2.2.2.2.1

theorem at117p10l9m17r32699 : Cell 117 644 10 9 17 true 32699 :=
  at117p10l9batch0Ok.2.2.2.2.2.2.2.1

theorem at117p10l9a17r32700 : Cell 117 644 10 9 17 false 32700 :=
  (Cell.halves (i := 10) (l := 9) at117p20l10a17r32700 at117p21l10a17r32700)

theorem at117p10l9m17r32700 : Cell 117 644 10 9 17 true 32700 :=
  (Cell.halves (i := 10) (l := 9) at117p20l10m17r32700 at117p21l10m17r32700)

private def at117p22l10batch0 : List Branch :=
  [⟨16, true, 32699, [], 0x0c5b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p22l10batch0Ok : proved 117 644 22 10 at117p22l10batch0 := by
  apply History.verify_sound (p := prefix22p10u117) prefix22p10u117Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p22l10m17r32699 : Cell 117 644 22 10 17 true 32699 :=
  at117p22l10batch0Ok.1

private def at117p23l10batch0 : List Branch :=
  [⟨16, true, 32699, [], 0x0d59⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p23l10batch0Ok : proved 117 644 23 10 at117p23l10batch0 := by
  apply History.verify_sound (p := prefix23p10u117) prefix23p10u117Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p23l10m17r32699 : Cell 117 644 23 10 17 true 32699 :=
  at117p23l10batch0Ok.1

private def at117p11l9batch0 : List Branch :=
  [⟨16, false, 32700, [], 0x0c5b⟩,
   ⟨16, false, 32698, [], 0x0c5a⟩,
   ⟨16, false, 32701, [], 0x0b5b⟩,
   ⟨16, false, 32699, [], 0x0c59⟩,
   ⟨16, true, 32700, [], 0x0d5b⟩,
   ⟨16, true, 32698, [], 0x0c5a⟩,
   ⟨16, true, 32702, [], 0x0d5a⟩,
   ⟨16, true, 32697, [], 0x0c5a⟩,
   ⟨16, true, 32701, [], 0x0d5b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p11l9batch0Ok : proved 117 644 11 9 at117p11l9batch0 := by
  apply History.verify_sound (p := prefix11p9u117) prefix11p9u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at117p11l9a17r32700 : Cell 117 644 11 9 17 false 32700 :=
  at117p11l9batch0Ok.1

theorem at117p11l9a17r32698 : Cell 117 644 11 9 17 false 32698 :=
  at117p11l9batch0Ok.2.1

theorem at117p11l9a17r32701 : Cell 117 644 11 9 17 false 32701 :=
  at117p11l9batch0Ok.2.2.1

theorem at117p11l9a17r32699 : Cell 117 644 11 9 17 false 32699 :=
  at117p11l9batch0Ok.2.2.2.1

theorem at117p11l9m17r32700 : Cell 117 644 11 9 17 true 32700 :=
  at117p11l9batch0Ok.2.2.2.2.1

theorem at117p11l9m17r32698 : Cell 117 644 11 9 17 true 32698 :=
  at117p11l9batch0Ok.2.2.2.2.2.1

theorem at117p11l9m17r32702 : Cell 117 644 11 9 17 true 32702 :=
  at117p11l9batch0Ok.2.2.2.2.2.2.1

theorem at117p11l9m17r32697 : Cell 117 644 11 9 17 true 32697 :=
  at117p11l9batch0Ok.2.2.2.2.2.2.2.1

theorem at117p11l9m17r32701 : Cell 117 644 11 9 17 true 32701 :=
  at117p11l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at117p11l9m17r32699 : Cell 117 644 11 9 17 true 32699 :=
  (Cell.halves (i := 11) (l := 9) at117p22l10m17r32699 at117p23l10m17r32699)

end CollatzLocal.Narrow.TwinClaim
end
