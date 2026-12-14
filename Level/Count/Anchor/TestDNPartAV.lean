module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAT
public import Level.Count.Angles.PrefixCM
public import Level.Count.Angles.PrefixCN
public import Level.Count.Angles.PrefixAV

/-! # The unmarked estimate at binary skip 117 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at117p12l8batch0 : List Branch :=
  [⟨16, false, 32698, [], 0x0c57⟩,
   ⟨16, true, 32700, [], 0x0b5a⟩,
   ⟨16, true, 32702, [], 0x0c59⟩,
   ⟨16, true, 32697, [], 0x0b58⟩,
   ⟨16, true, 32701, [], 0x0d58⟩,
   ⟨16, true, 32699, [], 0x0b5a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p12l8batch0Ok : proved 117 644 12 8 at117p12l8batch0 := by
  apply History.verify_sound (p := prefix12p8u117) prefix12p8u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at117p12l8a17r32698 : Cell 117 644 12 8 17 false 32698 :=
  at117p12l8batch0Ok.1

theorem at117p12l8m17r32700 : Cell 117 644 12 8 17 true 32700 :=
  at117p12l8batch0Ok.2.1

theorem at117p12l8m17r32702 : Cell 117 644 12 8 17 true 32702 :=
  at117p12l8batch0Ok.2.2.1

theorem at117p12l8m17r32697 : Cell 117 644 12 8 17 true 32697 :=
  at117p12l8batch0Ok.2.2.2.1

theorem at117p12l8m17r32701 : Cell 117 644 12 8 17 true 32701 :=
  at117p12l8batch0Ok.2.2.2.2.1

theorem at117p12l8m17r32699 : Cell 117 644 12 8 17 true 32699 :=
  at117p12l8batch0Ok.2.2.2.2.2.1

private def at117p26l9batch0 : List Branch :=
  [⟨16, true, 32699, [], 0x095b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p26l9batch0Ok : proved 117 644 26 9 at117p26l9batch0 := by
  apply History.verify_sound (p := prefix26p9u117) prefix26p9u117Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p26l9m17r32699 : Cell 117 644 26 9 17 true 32699 :=
  at117p26l9batch0Ok.1

private def at117p27l9batch0 : List Branch :=
  [⟨16, true, 32699, [], 0x0d56⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p27l9batch0Ok : proved 117 644 27 9 at117p27l9batch0 := by
  apply History.verify_sound (p := prefix27p9u117) prefix27p9u117Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p27l9m17r32699 : Cell 117 644 27 9 17 true 32699 :=
  at117p27l9batch0Ok.1

private def at117p13l8batch0 : List Branch :=
  [⟨16, false, 32698, [], 0x0a5a⟩,
   ⟨16, true, 32700, [], 0x0b59⟩,
   ⟨16, true, 32702, [], 0x0b5a⟩,
   ⟨16, true, 32697, [], 0x0a5a⟩,
   ⟨16, true, 32701, [], 0x0b5a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p13l8batch0Ok : proved 117 644 13 8 at117p13l8batch0 := by
  apply History.verify_sound (p := prefix13p8u117) prefix13p8u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at117p13l8a17r32698 : Cell 117 644 13 8 17 false 32698 :=
  at117p13l8batch0Ok.1

theorem at117p13l8m17r32700 : Cell 117 644 13 8 17 true 32700 :=
  at117p13l8batch0Ok.2.1

theorem at117p13l8m17r32702 : Cell 117 644 13 8 17 true 32702 :=
  at117p13l8batch0Ok.2.2.1

theorem at117p13l8m17r32697 : Cell 117 644 13 8 17 true 32697 :=
  at117p13l8batch0Ok.2.2.2.1

theorem at117p13l8m17r32701 : Cell 117 644 13 8 17 true 32701 :=
  at117p13l8batch0Ok.2.2.2.2.1

theorem at117p13l8m17r32699 : Cell 117 644 13 8 17 true 32699 :=
  (Cell.halves (i := 13) (l := 8) at117p26l9m17r32699 at117p27l9m17r32699)

end CollatzLocal.Narrow.TwinClaim
end
