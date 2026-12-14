module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBC
public import Level.Count.Anchor.TestDNPartU
public import Level.Count.Angles.PrefixAF
public import Level.Count.Angles.PrefixBS
public import Level.Count.Angles.PrefixCC
public import Level.Count.Angles.PrefixCF
public import Level.Count.Angles.PrefixBU
public import Level.Count.Angles.PrefixAJ

/-! # The unmarked estimate at binary skip 117 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at117p35l12batch0 : List Branch :=
  [⟨16, true, 32700, [], 0x0c5d12530000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p35l12batch0Ok : proved 117 644 35 12 at117p35l12batch0 := by
  apply History.verify_sound (p := (warm 35 12 117)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p35l12m17r32700 : Cell 117 644 35 12 17 true 32700 :=
  at117p35l12batch0Ok.1

private def at117p17l11batch0 : List Branch :=
  [⟨16, false, 32700, [], 0x0d5a⟩,
   ⟨16, true, 32698, [], 0x0d5b⟩,
   ⟨16, true, 32697, [], 0x0d5a⟩,
   ⟨16, true, 32701, [], 0x0e5a⟩,
   ⟨16, true, 32699, [], 0x0e5b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p17l11batch0Ok : proved 117 644 17 11 at117p17l11batch0 := by
  apply History.verify_sound (p := prefix17p11u117) prefix17p11u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at117p17l11a17r32700 : Cell 117 644 17 11 17 false 32700 :=
  at117p17l11batch0Ok.1

theorem at117p17l11m17r32698 : Cell 117 644 17 11 17 true 32698 :=
  at117p17l11batch0Ok.2.1

theorem at117p17l11m17r32697 : Cell 117 644 17 11 17 true 32697 :=
  at117p17l11batch0Ok.2.2.1

theorem at117p17l11m17r32701 : Cell 117 644 17 11 17 true 32701 :=
  at117p17l11batch0Ok.2.2.2.1

theorem at117p17l11m17r32699 : Cell 117 644 17 11 17 true 32699 :=
  at117p17l11batch0Ok.2.2.2.2.1

theorem at117p17l11m17r32700 : Cell 117 644 17 11 17 true 32700 :=
  (Cell.halves (i := 17) (l := 11) at117p34l12m17r32700 at117p35l12m17r32700)

private def at117p8l10batch0 : List Branch :=
  [⟨16, false, 32696, [], 0x0c5a⟩,
   ⟨16, false, 32698, [], 0x0d5b⟩,
   ⟨16, false, 32697, [], 0x0c5b⟩,
   ⟨16, false, 32701, [], 0x0d5b⟩,
   ⟨16, false, 32699, [], 0x0d5b⟩,
   ⟨16, true, 32696, [], 0x0c5b⟩,
   ⟨16, true, 32702, [], 0x0e5a⟩,
   ⟨16, true, 32695, [], 0x0c5a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p8l10batch0Ok : proved 117 644 8 10 at117p8l10batch0 := by
  apply History.verify_sound (p := prefix8p10u117) prefix8p10u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at117p8l10a17r32696 : Cell 117 644 8 10 17 false 32696 :=
  at117p8l10batch0Ok.1

theorem at117p8l10a17r32698 : Cell 117 644 8 10 17 false 32698 :=
  at117p8l10batch0Ok.2.1

theorem at117p8l10a17r32697 : Cell 117 644 8 10 17 false 32697 :=
  at117p8l10batch0Ok.2.2.1

theorem at117p8l10a17r32701 : Cell 117 644 8 10 17 false 32701 :=
  at117p8l10batch0Ok.2.2.2.1

theorem at117p8l10a17r32699 : Cell 117 644 8 10 17 false 32699 :=
  at117p8l10batch0Ok.2.2.2.2.1

theorem at117p8l10m17r32696 : Cell 117 644 8 10 17 true 32696 :=
  at117p8l10batch0Ok.2.2.2.2.2.1

theorem at117p8l10m17r32702 : Cell 117 644 8 10 17 true 32702 :=
  at117p8l10batch0Ok.2.2.2.2.2.2.1

theorem at117p8l10m17r32695 : Cell 117 644 8 10 17 true 32695 :=
  at117p8l10batch0Ok.2.2.2.2.2.2.2.1

theorem at117p8l10a17r32700 : Cell 117 644 8 10 17 false 32700 :=
  (Cell.halves (i := 8) (l := 10) at117p16l11a17r32700 at117p17l11a17r32700)

theorem at117p8l10m17r32700 : Cell 117 644 8 10 17 true 32700 :=
  (Cell.halves (i := 8) (l := 10) at117p16l11m17r32700 at117p17l11m17r32700)

theorem at117p8l10m17r32698 : Cell 117 644 8 10 17 true 32698 :=
  (Cell.halves (i := 8) (l := 10) at117p16l11m17r32698 at117p17l11m17r32698)

theorem at117p8l10m17r32697 : Cell 117 644 8 10 17 true 32697 :=
  (Cell.halves (i := 8) (l := 10) at117p16l11m17r32697 at117p17l11m17r32697)

theorem at117p8l10m17r32701 : Cell 117 644 8 10 17 true 32701 :=
  (Cell.halves (i := 8) (l := 10) at117p16l11m17r32701 at117p17l11m17r32701)

theorem at117p8l10m17r32699 : Cell 117 644 8 10 17 true 32699 :=
  (Cell.halves (i := 8) (l := 10) at117p16l11m17r32699 at117p17l11m17r32699)

private def at117p18l11batch0 : List Branch :=
  [⟨16, false, 32697, [], 0x0c59⟩,
   ⟨16, true, 32696, [], 0x0b5c⟩,
   ⟨16, true, 32700, [], 0x0d5c⟩,
   ⟨16, true, 32699, [], 0x0d5c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p18l11batch0Ok : proved 117 644 18 11 at117p18l11batch0 := by
  apply History.verify_sound (p := prefix18p11u117) prefix18p11u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at117p18l11a17r32697 : Cell 117 644 18 11 17 false 32697 :=
  at117p18l11batch0Ok.1

theorem at117p18l11m17r32696 : Cell 117 644 18 11 17 true 32696 :=
  at117p18l11batch0Ok.2.1

theorem at117p18l11m17r32700 : Cell 117 644 18 11 17 true 32700 :=
  at117p18l11batch0Ok.2.2.1

theorem at117p18l11m17r32699 : Cell 117 644 18 11 17 true 32699 :=
  at117p18l11batch0Ok.2.2.2.1

private def at117p38l12batch0 : List Branch :=
  [⟨16, true, 32696, [], 0x0a5f155800000a5e00000a5e00000a5d0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p38l12batch0Ok : proved 117 644 38 12 at117p38l12batch0 := by
  apply History.verify_sound (p := prefix38p12u117) prefix38p12u117Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p38l12m17r32696 : Cell 117 644 38 12 17 true 32696 :=
  at117p38l12batch0Ok.1

private def at117p39l12batch0 : List Branch :=
  [⟨16, true, 32696, [], 0x0b5c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p39l12batch0Ok : proved 117 644 39 12 at117p39l12batch0 := by
  apply History.verify_sound (p := prefix39p12u117) prefix39p12u117Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p39l12m17r32696 : Cell 117 644 39 12 17 true 32696 :=
  at117p39l12batch0Ok.1

private def at117p19l11batch0 : List Branch :=
  [⟨16, false, 32697, [], 0x0b5c⟩,
   ⟨16, true, 32700, [], 0x0e5b⟩,
   ⟨16, true, 32699, [], 0x0d5b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p19l11batch0Ok : proved 117 644 19 11 at117p19l11batch0 := by
  apply History.verify_sound (p := prefix19p11u117) prefix19p11u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at117p19l11a17r32697 : Cell 117 644 19 11 17 false 32697 :=
  at117p19l11batch0Ok.1

theorem at117p19l11m17r32700 : Cell 117 644 19 11 17 true 32700 :=
  at117p19l11batch0Ok.2.1

theorem at117p19l11m17r32699 : Cell 117 644 19 11 17 true 32699 :=
  at117p19l11batch0Ok.2.2.1

theorem at117p19l11m17r32696 : Cell 117 644 19 11 17 true 32696 :=
  (Cell.halves (i := 19) (l := 11) at117p38l12m17r32696 at117p39l12m17r32696)

private def at117p9l10batch0 : List Branch :=
  [⟨16, false, 32696, [], 0x0b5b⟩,
   ⟨16, false, 32700, [], 0x0d5b⟩,
   ⟨16, false, 32698, [], 0x0c5b⟩,
   ⟨16, false, 32701, [], 0x0d5a⟩,
   ⟨16, false, 32699, [], 0x0e5a⟩,
   ⟨16, true, 32698, [], 0x0e5b⟩,
   ⟨16, true, 32702, [], 0x0d5b⟩,
   ⟨16, true, 32697, [], 0x0d5b⟩,
   ⟨16, true, 32701, [], 0x0e5b⟩,
   ⟨16, true, 32695, [], 0x0b5b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p9l10batch0Ok : proved 117 644 9 10 at117p9l10batch0 := by
  apply History.verify_sound (p := prefix9p10u117) prefix9p10u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at117p9l10a17r32696 : Cell 117 644 9 10 17 false 32696 :=
  at117p9l10batch0Ok.1

theorem at117p9l10a17r32700 : Cell 117 644 9 10 17 false 32700 :=
  at117p9l10batch0Ok.2.1

theorem at117p9l10a17r32698 : Cell 117 644 9 10 17 false 32698 :=
  at117p9l10batch0Ok.2.2.1

theorem at117p9l10a17r32701 : Cell 117 644 9 10 17 false 32701 :=
  at117p9l10batch0Ok.2.2.2.1

theorem at117p9l10a17r32699 : Cell 117 644 9 10 17 false 32699 :=
  at117p9l10batch0Ok.2.2.2.2.1

theorem at117p9l10m17r32698 : Cell 117 644 9 10 17 true 32698 :=
  at117p9l10batch0Ok.2.2.2.2.2.1

theorem at117p9l10m17r32702 : Cell 117 644 9 10 17 true 32702 :=
  at117p9l10batch0Ok.2.2.2.2.2.2.1

theorem at117p9l10m17r32697 : Cell 117 644 9 10 17 true 32697 :=
  at117p9l10batch0Ok.2.2.2.2.2.2.2.1

theorem at117p9l10m17r32701 : Cell 117 644 9 10 17 true 32701 :=
  at117p9l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at117p9l10m17r32695 : Cell 117 644 9 10 17 true 32695 :=
  at117p9l10batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at117p9l10a17r32697 : Cell 117 644 9 10 17 false 32697 :=
  (Cell.halves (i := 9) (l := 10) at117p18l11a17r32697 at117p19l11a17r32697)

theorem at117p9l10m17r32696 : Cell 117 644 9 10 17 true 32696 :=
  (Cell.halves (i := 9) (l := 10) at117p18l11m17r32696 at117p19l11m17r32696)

theorem at117p9l10m17r32700 : Cell 117 644 9 10 17 true 32700 :=
  (Cell.halves (i := 9) (l := 10) at117p18l11m17r32700 at117p19l11m17r32700)

theorem at117p9l10m17r32699 : Cell 117 644 9 10 17 true 32699 :=
  (Cell.halves (i := 9) (l := 10) at117p18l11m17r32699 at117p19l11m17r32699)

end CollatzLocal.Narrow.TwinClaim
end
