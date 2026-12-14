module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixCP
public import Level.Count.Angles.PrefixCQ
public import Level.Count.Angles.PrefixAZ

/-! # The unmarked estimate at binary skip 165 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at165p30l10batch0 : List Branch :=
  [⟨17, false, 65442, [], 0x0c7b13700000⟩,
   ⟨17, true, 65442, [], 0x0e7a⟩,
   ⟨17, true, 65441, [], 0x0e7a⟩,
   ⟨17, true, 65443, [], 0x0e7a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p30l10batch0Ok : proved 165 802 30 10 at165p30l10batch0 := by
  apply History.verify_sound (p := prefix30p10u165) prefix30p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at165p30l10a18r65442 : Cell 165 802 30 10 18 false 65442 :=
  at165p30l10batch0Ok.1

theorem at165p30l10m18r65442 : Cell 165 802 30 10 18 true 65442 :=
  at165p30l10batch0Ok.2.1

theorem at165p30l10m18r65441 : Cell 165 802 30 10 18 true 65441 :=
  at165p30l10batch0Ok.2.2.1

theorem at165p30l10m18r65443 : Cell 165 802 30 10 18 true 65443 :=
  at165p30l10batch0Ok.2.2.2.1

private def at165p31l10batch0 : List Branch :=
  [⟨17, false, 65442, [], 0x0d7a⟩,
   ⟨17, true, 65442, [], 0x0e7a⟩,
   ⟨17, true, 65441, [], 0x0d7b13700000⟩,
   ⟨17, true, 65443, [], 0x0c7c16700000157000001470000013700000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p31l10batch0Ok : proved 165 802 31 10 at165p31l10batch0 := by
  apply History.verify_sound (p := prefix31p10u165) prefix31p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at165p31l10a18r65442 : Cell 165 802 31 10 18 false 65442 :=
  at165p31l10batch0Ok.1

theorem at165p31l10m18r65442 : Cell 165 802 31 10 18 true 65442 :=
  at165p31l10batch0Ok.2.1

theorem at165p31l10m18r65441 : Cell 165 802 31 10 18 true 65441 :=
  at165p31l10batch0Ok.2.2.1

theorem at165p31l10m18r65443 : Cell 165 802 31 10 18 true 65443 :=
  at165p31l10batch0Ok.2.2.2.1

private def at165p15l9batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0d79⟩,
   ⟨17, false, 65444, [], 0x0e78⟩,
   ⟨17, false, 65446, [], 0x0c78⟩,
   ⟨17, false, 65441, [], 0x0e78⟩,
   ⟨17, false, 65445, [], 0x0c79⟩,
   ⟨17, false, 65443, [], 0x0e79⟩,
   ⟨17, false, 65439, [], 0x0c7a⟩,
   ⟨17, true, 65440, [], 0x0e79⟩,
   ⟨17, true, 65444, [], 0x0e7a⟩,
   ⟨17, true, 65446, [], 0x0d7a⟩,
   ⟨17, true, 65438, [], 0x0c79⟩,
   ⟨17, true, 65445, [], 0x0e79⟩,
   ⟨17, true, 65439, [], 0x0d79⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p15l9batch0Ok : proved 165 802 15 9 at165p15l9batch0 := by
  apply History.verify_sound (p := prefix15p9u165) prefix15p9u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at165p15l9a18r65440 : Cell 165 802 15 9 18 false 65440 :=
  at165p15l9batch0Ok.1

theorem at165p15l9a18r65444 : Cell 165 802 15 9 18 false 65444 :=
  at165p15l9batch0Ok.2.1

theorem at165p15l9a18r65446 : Cell 165 802 15 9 18 false 65446 :=
  at165p15l9batch0Ok.2.2.1

theorem at165p15l9a18r65441 : Cell 165 802 15 9 18 false 65441 :=
  at165p15l9batch0Ok.2.2.2.1

theorem at165p15l9a18r65445 : Cell 165 802 15 9 18 false 65445 :=
  at165p15l9batch0Ok.2.2.2.2.1

theorem at165p15l9a18r65443 : Cell 165 802 15 9 18 false 65443 :=
  at165p15l9batch0Ok.2.2.2.2.2.1

theorem at165p15l9a18r65439 : Cell 165 802 15 9 18 false 65439 :=
  at165p15l9batch0Ok.2.2.2.2.2.2.1

theorem at165p15l9m18r65440 : Cell 165 802 15 9 18 true 65440 :=
  at165p15l9batch0Ok.2.2.2.2.2.2.2.1

theorem at165p15l9m18r65444 : Cell 165 802 15 9 18 true 65444 :=
  at165p15l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at165p15l9m18r65446 : Cell 165 802 15 9 18 true 65446 :=
  at165p15l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at165p15l9m18r65438 : Cell 165 802 15 9 18 true 65438 :=
  at165p15l9batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at165p15l9m18r65445 : Cell 165 802 15 9 18 true 65445 :=
  at165p15l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at165p15l9m18r65439 : Cell 165 802 15 9 18 true 65439 :=
  at165p15l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at165p15l9a18r65442 : Cell 165 802 15 9 18 false 65442 :=
  (Cell.halves (i := 15) (l := 9) at165p30l10a18r65442 at165p31l10a18r65442)

theorem at165p15l9m18r65442 : Cell 165 802 15 9 18 true 65442 :=
  (Cell.halves (i := 15) (l := 9) at165p30l10m18r65442 at165p31l10m18r65442)

theorem at165p15l9m18r65441 : Cell 165 802 15 9 18 true 65441 :=
  (Cell.halves (i := 15) (l := 9) at165p30l10m18r65441 at165p31l10m18r65441)

theorem at165p15l9m18r65443 : Cell 165 802 15 9 18 true 65443 :=
  (Cell.halves (i := 15) (l := 9) at165p30l10m18r65443 at165p31l10m18r65443)

end CollatzLocal.Narrow.TwinClaim
end
