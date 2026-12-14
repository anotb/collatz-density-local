module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAR
public import Level.Count.Anchor.TestDNPartY

/-! # The unmarked estimate at binary skip 117 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at117p23l11batch0 : List Branch :=
  [⟨16, true, 32700, [], 0x0c5c⟩,
   ⟨16, true, 32694, [], 0x0a5c⟩,
   ⟨16, true, 32702, [], 0x0c5b⟩,
   ⟨16, true, 32701, [], 0x0c5c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p23l11batch0Ok : proved 117 644 23 11 at117p23l11batch0 := by
  apply History.verify_sound (p := (warm 23 11 117)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at117p23l11m17r32700 : Cell 117 644 23 11 17 true 32700 :=
  at117p23l11batch0Ok.1

theorem at117p23l11m17r32694 : Cell 117 644 23 11 17 true 32694 :=
  at117p23l11batch0Ok.2.1

theorem at117p23l11m17r32702 : Cell 117 644 23 11 17 true 32702 :=
  at117p23l11batch0Ok.2.2.1

theorem at117p23l11m17r32701 : Cell 117 644 23 11 17 true 32701 :=
  at117p23l11batch0Ok.2.2.2.1

private def at117p11l10batch0 : List Branch :=
  [⟨16, false, 32700, [], 0x0d5a⟩,
   ⟨16, false, 32698, [], 0x0c5b⟩,
   ⟨16, false, 32702, [], 0x0d58⟩,
   ⟨16, false, 32697, [], 0x0c5a⟩,
   ⟨16, false, 32701, [], 0x0d59⟩,
   ⟨16, false, 32699, [], 0x0c5b⟩,
   ⟨16, true, 32698, [], 0x0d5b⟩,
   ⟨16, true, 32697, [], 0x0d5a⟩,
   ⟨16, true, 32699, [], 0x0e5b⟩,
   ⟨16, true, 32695, [], 0x0b5b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p11l10batch0Ok : proved 117 644 11 10 at117p11l10batch0 := by
  apply History.verify_sound (p := prefix11p10u117) prefix11p10u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at117p11l10a17r32700 : Cell 117 644 11 10 17 false 32700 :=
  at117p11l10batch0Ok.1

theorem at117p11l10a17r32698 : Cell 117 644 11 10 17 false 32698 :=
  at117p11l10batch0Ok.2.1

theorem at117p11l10a17r32702 : Cell 117 644 11 10 17 false 32702 :=
  at117p11l10batch0Ok.2.2.1

theorem at117p11l10a17r32697 : Cell 117 644 11 10 17 false 32697 :=
  at117p11l10batch0Ok.2.2.2.1

theorem at117p11l10a17r32701 : Cell 117 644 11 10 17 false 32701 :=
  at117p11l10batch0Ok.2.2.2.2.1

theorem at117p11l10a17r32699 : Cell 117 644 11 10 17 false 32699 :=
  at117p11l10batch0Ok.2.2.2.2.2.1

theorem at117p11l10m17r32698 : Cell 117 644 11 10 17 true 32698 :=
  at117p11l10batch0Ok.2.2.2.2.2.2.1

theorem at117p11l10m17r32697 : Cell 117 644 11 10 17 true 32697 :=
  at117p11l10batch0Ok.2.2.2.2.2.2.2.1

theorem at117p11l10m17r32699 : Cell 117 644 11 10 17 true 32699 :=
  at117p11l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at117p11l10m17r32695 : Cell 117 644 11 10 17 true 32695 :=
  at117p11l10batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at117p11l10m17r32700 : Cell 117 644 11 10 17 true 32700 :=
  (Cell.halves (i := 11) (l := 10) at117p22l11m17r32700 at117p23l11m17r32700)

theorem at117p11l10m17r32694 : Cell 117 644 11 10 17 true 32694 :=
  (Cell.halves (i := 11) (l := 10) at117p22l11m17r32694 at117p23l11m17r32694)

theorem at117p11l10m17r32702 : Cell 117 644 11 10 17 true 32702 :=
  (Cell.halves (i := 11) (l := 10) at117p22l11m17r32702 at117p23l11m17r32702)

theorem at117p11l10m17r32701 : Cell 117 644 11 10 17 true 32701 :=
  (Cell.halves (i := 11) (l := 10) at117p22l11m17r32701 at117p23l11m17r32701)

end CollatzLocal.Narrow.TwinClaim
end
