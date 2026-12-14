module

public import Level.Count.Estimate.TwinClaimHistory

/-! # The unmarked estimate at binary skip 117 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at117p44l12batch0 : List Branch :=
  [⟨16, true, 32694, [], 0x0a5c⟩,
   ⟨16, true, 32702, [], 0x0b5e1353000012530000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p44l12batch0Ok : proved 117 644 44 12 at117p44l12batch0 := by
  apply History.verify_sound (p := (warm 44 12 117)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at117p44l12m17r32694 : Cell 117 644 44 12 17 true 32694 :=
  at117p44l12batch0Ok.1

theorem at117p44l12m17r32702 : Cell 117 644 44 12 17 true 32702 :=
  at117p44l12batch0Ok.2.1

private def at117p45l12batch0 : List Branch :=
  [⟨16, true, 32694, [], 0x0a5e145600000a5d00000a5d0000⟩,
   ⟨16, true, 32702, [], 0x0b5c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p45l12batch0Ok : proved 117 644 45 12 at117p45l12batch0 := by
  apply History.verify_sound (p := (warm 45 12 117)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at117p45l12m17r32694 : Cell 117 644 45 12 17 true 32694 :=
  at117p45l12batch0Ok.1

theorem at117p45l12m17r32702 : Cell 117 644 45 12 17 true 32702 :=
  at117p45l12batch0Ok.2.1

private def at117p22l11batch0 : List Branch :=
  [⟨16, true, 32700, [], 0x0e5a⟩,
   ⟨16, true, 32701, [], 0x0e59⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p22l11batch0Ok : proved 117 644 22 11 at117p22l11batch0 := by
  apply History.verify_sound (p := (warm 22 11 117)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at117p22l11m17r32700 : Cell 117 644 22 11 17 true 32700 :=
  at117p22l11batch0Ok.1

theorem at117p22l11m17r32701 : Cell 117 644 22 11 17 true 32701 :=
  at117p22l11batch0Ok.2.1

theorem at117p22l11m17r32694 : Cell 117 644 22 11 17 true 32694 :=
  (Cell.halves (i := 22) (l := 11) at117p44l12m17r32694 at117p45l12m17r32694)

theorem at117p22l11m17r32702 : Cell 117 644 22 11 17 true 32702 :=
  (Cell.halves (i := 22) (l := 11) at117p44l12m17r32702 at117p45l12m17r32702)

end CollatzLocal.Narrow.TwinClaim
end
