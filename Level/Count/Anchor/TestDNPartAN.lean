module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAU
public import Level.Count.Anchor.TestDNPartAM
public import Level.Count.Angles.PrefixBZ
public import Level.Count.Angles.PrefixCA
public import Level.Count.Angles.PrefixAW

/-! # The unmarked estimate at binary skip 117 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at117p12l9batch0 : List Branch :=
  [⟨16, false, 32698, [], 0x0b5a⟩,
   ⟨16, false, 32701, [], 0x0c5a⟩,
   ⟨16, true, 32698, [], 0x0d59⟩,
   ⟨16, true, 32702, [], 0x0c5b⟩,
   ⟨16, true, 32701, [], 0x0e5a⟩,
   ⟨16, true, 32699, [], 0x0d5a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p12l9batch0Ok : proved 117 644 12 9 at117p12l9batch0 := by
  apply History.verify_sound (p := prefix12p9u117) prefix12p9u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at117p12l9a17r32698 : Cell 117 644 12 9 17 false 32698 :=
  at117p12l9batch0Ok.1

theorem at117p12l9a17r32701 : Cell 117 644 12 9 17 false 32701 :=
  at117p12l9batch0Ok.2.1

theorem at117p12l9m17r32698 : Cell 117 644 12 9 17 true 32698 :=
  at117p12l9batch0Ok.2.2.1

theorem at117p12l9m17r32702 : Cell 117 644 12 9 17 true 32702 :=
  at117p12l9batch0Ok.2.2.2.1

theorem at117p12l9m17r32701 : Cell 117 644 12 9 17 true 32701 :=
  at117p12l9batch0Ok.2.2.2.2.1

theorem at117p12l9m17r32699 : Cell 117 644 12 9 17 true 32699 :=
  at117p12l9batch0Ok.2.2.2.2.2.1

theorem at117p12l9m17r32700 : Cell 117 644 12 9 17 true 32700 :=
  (Cell.halves (i := 12) (l := 9) (Cell.halves (i := 24) (l := 10) (Cell.halves (i := 48) (l := 11) at117p96l12m17r32700 at117p97l12m17r32700) at117p49l11m17r32700) at117p25l10m17r32700)

private def at117p26l10batch0 : List Branch :=
  [⟨16, true, 32701, [], 0x0e58⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p26l10batch0Ok : proved 117 644 26 10 at117p26l10batch0 := by
  apply History.verify_sound (p := prefix26p10u117) prefix26p10u117Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p26l10m17r32701 : Cell 117 644 26 10 17 true 32701 :=
  at117p26l10batch0Ok.1

private def at117p27l10batch0 : List Branch :=
  [⟨16, true, 32701, [], 0x0b5b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p27l10batch0Ok : proved 117 644 27 10 at117p27l10batch0 := by
  apply History.verify_sound (p := prefix27p10u117) prefix27p10u117Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at117p27l10m17r32701 : Cell 117 644 27 10 17 true 32701 :=
  at117p27l10batch0Ok.1

private def at117p13l9batch0 : List Branch :=
  [⟨16, false, 32698, [], 0x0c58⟩,
   ⟨16, false, 32701, [], 0x0c59⟩,
   ⟨16, true, 32700, [], 0x0d5a⟩,
   ⟨16, true, 32698, [], 0x0c5b⟩,
   ⟨16, true, 32702, [], 0x0d59⟩,
   ⟨16, true, 32699, [], 0x0c5b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p13l9batch0Ok : proved 117 644 13 9 at117p13l9batch0 := by
  apply History.verify_sound (p := prefix13p9u117) prefix13p9u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at117p13l9a17r32698 : Cell 117 644 13 9 17 false 32698 :=
  at117p13l9batch0Ok.1

theorem at117p13l9a17r32701 : Cell 117 644 13 9 17 false 32701 :=
  at117p13l9batch0Ok.2.1

theorem at117p13l9m17r32700 : Cell 117 644 13 9 17 true 32700 :=
  at117p13l9batch0Ok.2.2.1

theorem at117p13l9m17r32698 : Cell 117 644 13 9 17 true 32698 :=
  at117p13l9batch0Ok.2.2.2.1

theorem at117p13l9m17r32702 : Cell 117 644 13 9 17 true 32702 :=
  at117p13l9batch0Ok.2.2.2.2.1

theorem at117p13l9m17r32699 : Cell 117 644 13 9 17 true 32699 :=
  at117p13l9batch0Ok.2.2.2.2.2.1

theorem at117p13l9m17r32701 : Cell 117 644 13 9 17 true 32701 :=
  (Cell.halves (i := 13) (l := 9) at117p26l10m17r32701 at117p27l10m17r32701)

end CollatzLocal.Narrow.TwinClaim
end
