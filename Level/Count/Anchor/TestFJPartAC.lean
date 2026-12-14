module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixCD
public import Level.Count.Angles.PrefixCE
public import Level.Count.Angles.PrefixCG
public import Level.Count.Angles.PrefixDQ
public import Level.Count.Angles.PrefixDR
public import Level.Count.Angles.PrefixBQ
public import Level.Count.Angles.PrefixAD
public import Level.Count.Angles.PrefixCY
public import Level.Count.Angles.PrefixDC
public import Level.Count.Angles.PrefixDD
public import Level.Count.Angles.PrefixCZ
public import Level.Count.Angles.PrefixAH

/-! # The unmarked estimate at binary skip 165 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at165p32l10batch0 : List Branch :=
  [⟨17, true, 65444, [], 0x0d7b13700000⟩,
   ⟨17, true, 65442, [], 0x0c7c157000001470000013700000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p32l10batch0Ok : proved 165 802 32 10 at165p32l10batch0 := by
  apply History.verify_sound (p := prefix32p10u165) prefix32p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at165p32l10m18r65444 : Cell 165 802 32 10 18 true 65444 :=
  at165p32l10batch0Ok.1

theorem at165p32l10m18r65442 : Cell 165 802 32 10 18 true 65442 :=
  at165p32l10batch0Ok.2.1

private def at165p33l10batch0 : List Branch :=
  [⟨17, true, 65444, [], 0x0e7a⟩,
   ⟨17, true, 65442, [], 0x0e7a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p33l10batch0Ok : proved 165 802 33 10 at165p33l10batch0 := by
  apply History.verify_sound (p := prefix33p10u165) prefix33p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at165p33l10m18r65444 : Cell 165 802 33 10 18 true 65444 :=
  at165p33l10batch0Ok.1

theorem at165p33l10m18r65442 : Cell 165 802 33 10 18 true 65442 :=
  at165p33l10batch0Ok.2.1

private def at165p16l9batch0 : List Branch :=
  [⟨17, false, 65442, [], 0x0d79⟩,
   ⟨17, false, 65443, [], 0x0d79⟩,
   ⟨17, true, 65441, [], 0x0e7a⟩,
   ⟨17, true, 65445, [], 0x0d7a⟩,
   ⟨17, true, 65443, [], 0x0f7a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p16l9batch0Ok : proved 165 802 16 9 at165p16l9batch0 := by
  apply History.verify_sound (p := prefix16p9u165) prefix16p9u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at165p16l9a18r65442 : Cell 165 802 16 9 18 false 65442 :=
  at165p16l9batch0Ok.1

theorem at165p16l9a18r65443 : Cell 165 802 16 9 18 false 65443 :=
  at165p16l9batch0Ok.2.1

theorem at165p16l9m18r65441 : Cell 165 802 16 9 18 true 65441 :=
  at165p16l9batch0Ok.2.2.1

theorem at165p16l9m18r65445 : Cell 165 802 16 9 18 true 65445 :=
  at165p16l9batch0Ok.2.2.2.1

theorem at165p16l9m18r65443 : Cell 165 802 16 9 18 true 65443 :=
  at165p16l9batch0Ok.2.2.2.2.1

theorem at165p16l9m18r65444 : Cell 165 802 16 9 18 true 65444 :=
  (Cell.halves (i := 16) (l := 9) at165p32l10m18r65444 at165p33l10m18r65444)

theorem at165p16l9m18r65442 : Cell 165 802 16 9 18 true 65442 :=
  (Cell.halves (i := 16) (l := 9) at165p32l10m18r65442 at165p33l10m18r65442)

private def at165p34l10batch0 : List Branch :=
  [⟨17, true, 65442, [], 0x0e79⟩,
   ⟨17, true, 65443, [], 0x0e7a13700000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p34l10batch0Ok : proved 165 802 34 10 at165p34l10batch0 := by
  apply History.verify_sound (p := prefix34p10u165) prefix34p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at165p34l10m18r65442 : Cell 165 802 34 10 18 true 65442 :=
  at165p34l10batch0Ok.1

theorem at165p34l10m18r65443 : Cell 165 802 34 10 18 true 65443 :=
  at165p34l10batch0Ok.2.1

private def at165p35l10batch0 : List Branch :=
  [⟨17, true, 65442, [], 0x0e7a⟩,
   ⟨17, true, 65443, [], 0x0e7a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p35l10batch0Ok : proved 165 802 35 10 at165p35l10batch0 := by
  apply History.verify_sound (p := prefix35p10u165) prefix35p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at165p35l10m18r65442 : Cell 165 802 35 10 18 true 65442 :=
  at165p35l10batch0Ok.1

theorem at165p35l10m18r65443 : Cell 165 802 35 10 18 true 65443 :=
  at165p35l10batch0Ok.2.1

private def at165p17l9batch0 : List Branch :=
  [⟨17, false, 65442, [], 0x0d79⟩,
   ⟨17, false, 65443, [], 0x0e78⟩,
   ⟨17, true, 65444, [], 0x0f79⟩,
   ⟨17, true, 65441, [], 0x0e79⟩,
   ⟨17, true, 65445, [], 0x0f77⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p17l9batch0Ok : proved 165 802 17 9 at165p17l9batch0 := by
  apply History.verify_sound (p := prefix17p9u165) prefix17p9u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at165p17l9a18r65442 : Cell 165 802 17 9 18 false 65442 :=
  at165p17l9batch0Ok.1

theorem at165p17l9a18r65443 : Cell 165 802 17 9 18 false 65443 :=
  at165p17l9batch0Ok.2.1

theorem at165p17l9m18r65444 : Cell 165 802 17 9 18 true 65444 :=
  at165p17l9batch0Ok.2.2.1

theorem at165p17l9m18r65441 : Cell 165 802 17 9 18 true 65441 :=
  at165p17l9batch0Ok.2.2.2.1

theorem at165p17l9m18r65445 : Cell 165 802 17 9 18 true 65445 :=
  at165p17l9batch0Ok.2.2.2.2.1

theorem at165p17l9m18r65442 : Cell 165 802 17 9 18 true 65442 :=
  (Cell.halves (i := 17) (l := 9) at165p34l10m18r65442 at165p35l10m18r65442)

theorem at165p17l9m18r65443 : Cell 165 802 17 9 18 true 65443 :=
  (Cell.halves (i := 17) (l := 9) at165p34l10m18r65443 at165p35l10m18r65443)

private def at165p8l8batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0e78⟩,
   ⟨17, false, 65444, [], 0x0e79⟩,
   ⟨17, false, 65441, [], 0x0e79⟩,
   ⟨17, false, 65445, [], 0x0d78⟩,
   ⟨17, true, 65440, [], 0x0e79⟩,
   ⟨17, true, 65446, [], 0x0e78⟩,
   ⟨17, true, 65439, [], 0x0e78⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p8l8batch0Ok : proved 165 802 8 8 at165p8l8batch0 := by
  apply History.verify_sound (p := prefix8p8u165) prefix8p8u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at165p8l8a18r65440 : Cell 165 802 8 8 18 false 65440 :=
  at165p8l8batch0Ok.1

theorem at165p8l8a18r65444 : Cell 165 802 8 8 18 false 65444 :=
  at165p8l8batch0Ok.2.1

theorem at165p8l8a18r65441 : Cell 165 802 8 8 18 false 65441 :=
  at165p8l8batch0Ok.2.2.1

theorem at165p8l8a18r65445 : Cell 165 802 8 8 18 false 65445 :=
  at165p8l8batch0Ok.2.2.2.1

theorem at165p8l8m18r65440 : Cell 165 802 8 8 18 true 65440 :=
  at165p8l8batch0Ok.2.2.2.2.1

theorem at165p8l8m18r65446 : Cell 165 802 8 8 18 true 65446 :=
  at165p8l8batch0Ok.2.2.2.2.2.1

theorem at165p8l8m18r65439 : Cell 165 802 8 8 18 true 65439 :=
  at165p8l8batch0Ok.2.2.2.2.2.2.1

theorem at165p8l8a18r65442 : Cell 165 802 8 8 18 false 65442 :=
  (Cell.halves (i := 8) (l := 8) at165p16l9a18r65442 at165p17l9a18r65442)

theorem at165p8l8a18r65443 : Cell 165 802 8 8 18 false 65443 :=
  (Cell.halves (i := 8) (l := 8) at165p16l9a18r65443 at165p17l9a18r65443)

theorem at165p8l8m18r65444 : Cell 165 802 8 8 18 true 65444 :=
  (Cell.halves (i := 8) (l := 8) at165p16l9m18r65444 at165p17l9m18r65444)

theorem at165p8l8m18r65442 : Cell 165 802 8 8 18 true 65442 :=
  (Cell.halves (i := 8) (l := 8) at165p16l9m18r65442 at165p17l9m18r65442)

theorem at165p8l8m18r65441 : Cell 165 802 8 8 18 true 65441 :=
  (Cell.halves (i := 8) (l := 8) at165p16l9m18r65441 at165p17l9m18r65441)

theorem at165p8l8m18r65445 : Cell 165 802 8 8 18 true 65445 :=
  (Cell.halves (i := 8) (l := 8) at165p16l9m18r65445 at165p17l9m18r65445)

theorem at165p8l8m18r65443 : Cell 165 802 8 8 18 true 65443 :=
  (Cell.halves (i := 8) (l := 8) at165p16l9m18r65443 at165p17l9m18r65443)

private def at165p18l9batch0 : List Branch :=
  [⟨17, false, 65442, [], 0x0d78⟩,
   ⟨17, true, 65444, [], 0x0e79⟩,
   ⟨17, true, 65442, [], 0x0f79⟩,
   ⟨17, true, 65441, [], 0x0e79⟩,
   ⟨17, true, 65443, [], 0x0f79⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p18l9batch0Ok : proved 165 802 18 9 at165p18l9batch0 := by
  apply History.verify_sound (p := prefix18p9u165) prefix18p9u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at165p18l9a18r65442 : Cell 165 802 18 9 18 false 65442 :=
  at165p18l9batch0Ok.1

theorem at165p18l9m18r65444 : Cell 165 802 18 9 18 true 65444 :=
  at165p18l9batch0Ok.2.1

theorem at165p18l9m18r65442 : Cell 165 802 18 9 18 true 65442 :=
  at165p18l9batch0Ok.2.2.1

theorem at165p18l9m18r65441 : Cell 165 802 18 9 18 true 65441 :=
  at165p18l9batch0Ok.2.2.2.1

theorem at165p18l9m18r65443 : Cell 165 802 18 9 18 true 65443 :=
  at165p18l9batch0Ok.2.2.2.2.1

private def at165p38l10batch0 : List Branch :=
  [⟨17, true, 65444, [], 0x0d7a⟩,
   ⟨17, true, 65442, [], 0x0d7a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p38l10batch0Ok : proved 165 802 38 10 at165p38l10batch0 := by
  apply History.verify_sound (p := prefix38p10u165) prefix38p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at165p38l10m18r65444 : Cell 165 802 38 10 18 true 65444 :=
  at165p38l10batch0Ok.1

theorem at165p38l10m18r65442 : Cell 165 802 38 10 18 true 65442 :=
  at165p38l10batch0Ok.2.1

private def at165p39l10batch0 : List Branch :=
  [⟨17, true, 65444, [], 0x0a7e19700000187000001770000016700000157000001470000013700000⟩,
   ⟨17, true, 65442, [], 0x0e78⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p39l10batch0Ok : proved 165 802 39 10 at165p39l10batch0 := by
  apply History.verify_sound (p := prefix39p10u165) prefix39p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at165p39l10m18r65444 : Cell 165 802 39 10 18 true 65444 :=
  at165p39l10batch0Ok.1

theorem at165p39l10m18r65442 : Cell 165 802 39 10 18 true 65442 :=
  at165p39l10batch0Ok.2.1

private def at165p19l9batch0 : List Branch :=
  [⟨17, false, 65442, [], 0x0d79⟩,
   ⟨17, true, 65441, [], 0x0e78⟩,
   ⟨17, true, 65443, [], 0x0e79⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p19l9batch0Ok : proved 165 802 19 9 at165p19l9batch0 := by
  apply History.verify_sound (p := prefix19p9u165) prefix19p9u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at165p19l9a18r65442 : Cell 165 802 19 9 18 false 65442 :=
  at165p19l9batch0Ok.1

theorem at165p19l9m18r65441 : Cell 165 802 19 9 18 true 65441 :=
  at165p19l9batch0Ok.2.1

theorem at165p19l9m18r65443 : Cell 165 802 19 9 18 true 65443 :=
  at165p19l9batch0Ok.2.2.1

theorem at165p19l9m18r65444 : Cell 165 802 19 9 18 true 65444 :=
  (Cell.halves (i := 19) (l := 9) at165p38l10m18r65444 at165p39l10m18r65444)

theorem at165p19l9m18r65442 : Cell 165 802 19 9 18 true 65442 :=
  (Cell.halves (i := 19) (l := 9) at165p38l10m18r65442 at165p39l10m18r65442)

private def at165p9l8batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0d79⟩,
   ⟨17, false, 65444, [], 0x0e78⟩,
   ⟨17, false, 65441, [], 0x0f77⟩,
   ⟨17, false, 65445, [], 0x0d79⟩,
   ⟨17, false, 65443, [], 0x0e79⟩,
   ⟨17, true, 65440, [], 0x1077⟩,
   ⟨17, true, 65446, [], 0x0f76⟩,
   ⟨17, true, 65445, [], 0x0e79⟩,
   ⟨17, true, 65439, [], 0x0d79⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p9l8batch0Ok : proved 165 802 9 8 at165p9l8batch0 := by
  apply History.verify_sound (p := prefix9p8u165) prefix9p8u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at165p9l8a18r65440 : Cell 165 802 9 8 18 false 65440 :=
  at165p9l8batch0Ok.1

theorem at165p9l8a18r65444 : Cell 165 802 9 8 18 false 65444 :=
  at165p9l8batch0Ok.2.1

theorem at165p9l8a18r65441 : Cell 165 802 9 8 18 false 65441 :=
  at165p9l8batch0Ok.2.2.1

theorem at165p9l8a18r65445 : Cell 165 802 9 8 18 false 65445 :=
  at165p9l8batch0Ok.2.2.2.1

theorem at165p9l8a18r65443 : Cell 165 802 9 8 18 false 65443 :=
  at165p9l8batch0Ok.2.2.2.2.1

theorem at165p9l8m18r65440 : Cell 165 802 9 8 18 true 65440 :=
  at165p9l8batch0Ok.2.2.2.2.2.1

theorem at165p9l8m18r65446 : Cell 165 802 9 8 18 true 65446 :=
  at165p9l8batch0Ok.2.2.2.2.2.2.1

theorem at165p9l8m18r65445 : Cell 165 802 9 8 18 true 65445 :=
  at165p9l8batch0Ok.2.2.2.2.2.2.2.1

theorem at165p9l8m18r65439 : Cell 165 802 9 8 18 true 65439 :=
  at165p9l8batch0Ok.2.2.2.2.2.2.2.2.1

theorem at165p9l8a18r65442 : Cell 165 802 9 8 18 false 65442 :=
  (Cell.halves (i := 9) (l := 8) at165p18l9a18r65442 at165p19l9a18r65442)

theorem at165p9l8m18r65444 : Cell 165 802 9 8 18 true 65444 :=
  (Cell.halves (i := 9) (l := 8) at165p18l9m18r65444 at165p19l9m18r65444)

theorem at165p9l8m18r65442 : Cell 165 802 9 8 18 true 65442 :=
  (Cell.halves (i := 9) (l := 8) at165p18l9m18r65442 at165p19l9m18r65442)

theorem at165p9l8m18r65441 : Cell 165 802 9 8 18 true 65441 :=
  (Cell.halves (i := 9) (l := 8) at165p18l9m18r65441 at165p19l9m18r65441)

theorem at165p9l8m18r65443 : Cell 165 802 9 8 18 true 65443 :=
  (Cell.halves (i := 9) (l := 8) at165p18l9m18r65443 at165p19l9m18r65443)

end CollatzLocal.Narrow.TwinClaim
end
