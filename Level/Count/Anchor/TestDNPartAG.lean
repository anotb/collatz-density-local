module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBA
public import Level.Count.Angles.PrefixBB
public import Level.Count.Angles.PrefixAE

/-! # The unmarked estimate at binary skip 117 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at117p32l11batch0 : List Branch :=
  [⟨16, true, 32700, [], 0x0c5c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p32l11batch0Ok : proved 117 644 32 11 at117p32l11batch0 := by
  apply History.verify_sound (p := (warm 32 11 117)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p32l11m17r32700 : Cell 117 644 32 11 17 true 32700 :=
  at117p32l11batch0Ok.1

private def at117p33l11batch0 : List Branch :=
  [⟨16, true, 32700, [], 0x0e59⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p33l11batch0Ok : proved 117 644 33 11 at117p33l11batch0 := by
  apply History.verify_sound (p := (warm 33 11 117)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p33l11m17r32700 : Cell 117 644 33 11 17 true 32700 :=
  at117p33l11batch0Ok.1

private def at117p16l10batch0 : List Branch :=
  [⟨16, false, 32697, [], 0x0d58⟩,
   ⟨16, true, 32701, [], 0x0e5a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p16l10batch0Ok : proved 117 644 16 10 at117p16l10batch0 := by
  apply History.verify_sound (p := prefix16p10u117) prefix16p10u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at117p16l10a17r32697 : Cell 117 644 16 10 17 false 32697 :=
  at117p16l10batch0Ok.1

theorem at117p16l10m17r32701 : Cell 117 644 16 10 17 true 32701 :=
  at117p16l10batch0Ok.2.1

theorem at117p16l10m17r32700 : Cell 117 644 16 10 17 true 32700 :=
  (Cell.halves (i := 16) (l := 10) at117p32l11m17r32700 at117p33l11m17r32700)

private def at117p17l10batch0 : List Branch :=
  [⟨16, false, 32697, [], 0x0a5b⟩,
   ⟨16, true, 32700, [], 0x0d5b⟩,
   ⟨16, true, 32701, [], 0x0c5b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p17l10batch0Ok : proved 117 644 17 10 at117p17l10batch0 := by
  apply History.verify_sound (p := prefix17p10u117) prefix17p10u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at117p17l10a17r32697 : Cell 117 644 17 10 17 false 32697 :=
  at117p17l10batch0Ok.1

theorem at117p17l10m17r32700 : Cell 117 644 17 10 17 true 32700 :=
  at117p17l10batch0Ok.2.1

theorem at117p17l10m17r32701 : Cell 117 644 17 10 17 true 32701 :=
  at117p17l10batch0Ok.2.2.1

private def at117p8l9batch0 : List Branch :=
  [⟨16, false, 32700, [], 0x0e5a⟩,
   ⟨12, false, 26, [], 0x0d52⟩,
   ⟨16, false, 16314, [], 0x1154⟩,
   ⟨16, false, 32698, [], 0x0c5a⟩,
   ⟨16, false, 32702, [], 0x0c5a⟩,
   ⟨16, false, 32701, [], 0x0d5a⟩,
   ⟨16, false, 32699, [], 0x0d5a⟩,
   ⟨16, true, 32696, [], 0x0e59⟩,
   ⟨11, true, 514, [], 0x0c57⟩,
   ⟨16, true, 32698, [], 0x0d5b⟩,
   ⟨16, true, 32702, [], 0x0e5a⟩,
   ⟨12, true, 401, [], 0x0d52⟩,
   ⟨16, true, 32697, [], 0x0d5a⟩,
   ⟨12, true, 437, [], 0x0e520f520f5200000000⟩,
   ⟨16, true, 32699, [], 0x0f5b⟩,
   ⟨16, true, 32695, [], 0x0b5b⟩,
   ⟨16, true, 32703, [], 0x0c5b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p8l9batch0Ok : proved 117 644 8 9 at117p8l9batch0 := by
  apply History.verify_sound (p := prefix8p9u117) prefix8p9u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at117p8l9a17r32700 : Cell 117 644 8 9 17 false 32700 :=
  at117p8l9batch0Ok.1

theorem at117p8l9a13r26 : Cell 117 644 8 9 13 false 26 :=
  at117p8l9batch0Ok.2.1

theorem at117p8l9a17r16314 : Cell 117 644 8 9 17 false 16314 :=
  at117p8l9batch0Ok.2.2.1

theorem at117p8l9a17r32698 : Cell 117 644 8 9 17 false 32698 :=
  at117p8l9batch0Ok.2.2.2.1

theorem at117p8l9a17r32702 : Cell 117 644 8 9 17 false 32702 :=
  at117p8l9batch0Ok.2.2.2.2.1

theorem at117p8l9a17r32701 : Cell 117 644 8 9 17 false 32701 :=
  at117p8l9batch0Ok.2.2.2.2.2.1

theorem at117p8l9a17r32699 : Cell 117 644 8 9 17 false 32699 :=
  at117p8l9batch0Ok.2.2.2.2.2.2.1

theorem at117p8l9m17r32696 : Cell 117 644 8 9 17 true 32696 :=
  at117p8l9batch0Ok.2.2.2.2.2.2.2.1

theorem at117p8l9m12r514 : Cell 117 644 8 9 12 true 514 :=
  at117p8l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at117p8l9m17r32698 : Cell 117 644 8 9 17 true 32698 :=
  at117p8l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at117p8l9m17r32702 : Cell 117 644 8 9 17 true 32702 :=
  at117p8l9batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at117p8l9m13r401 : Cell 117 644 8 9 13 true 401 :=
  at117p8l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at117p8l9m17r32697 : Cell 117 644 8 9 17 true 32697 :=
  at117p8l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at117p8l9m13r437 : Cell 117 644 8 9 13 true 437 :=
  at117p8l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at117p8l9m17r32699 : Cell 117 644 8 9 17 true 32699 :=
  at117p8l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at117p8l9m17r32695 : Cell 117 644 8 9 17 true 32695 :=
  at117p8l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at117p8l9m17r32703 : Cell 117 644 8 9 17 true 32703 :=
  at117p8l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at117p8l9a17r32697 : Cell 117 644 8 9 17 false 32697 :=
  (Cell.halves (i := 8) (l := 9) at117p16l10a17r32697 at117p17l10a17r32697)

theorem at117p8l9m17r32700 : Cell 117 644 8 9 17 true 32700 :=
  (Cell.halves (i := 8) (l := 9) at117p16l10m17r32700 at117p17l10m17r32700)

theorem at117p8l9m17r32701 : Cell 117 644 8 9 17 true 32701 :=
  (Cell.halves (i := 8) (l := 9) at117p16l10m17r32701 at117p17l10m17r32701)

end CollatzLocal.Narrow.TwinClaim
end
