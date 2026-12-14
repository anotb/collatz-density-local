module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixDK
public import Level.Count.Angles.PrefixCL
public import Level.Count.Angles.PrefixAU
public import Level.Count.Angles.PrefixBZ
public import Level.Count.Angles.PrefixCA
public import Level.Count.Angles.PrefixAW
public import Level.Count.Angles.PrefixCO
public import Level.Count.Angles.PrefixDP
public import Level.Count.Angles.PrefixAY

/-! # The unmarked estimate at binary skip 165 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at165p24l10batch0 : List Branch :=
  [⟨17, false, 65442, [], 0x0e7a⟩,
   ⟨17, false, 65441, [], 0x0d7a13700000⟩,
   ⟨17, false, 65443, [], 0x0f79⟩,
   ⟨17, true, 65440, [], 0x0f79⟩,
   ⟨17, true, 65444, [], 0x117a⟩,
   ⟨17, true, 65442, [], 0x0e7b1470000013700000⟩,
   ⟨17, true, 65441, [], 0x0e7b1470000013700000⟩,
   ⟨17, true, 65443, [], 0x0e7b13700000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p24l10batch0Ok : proved 165 802 24 10 at165p24l10batch0 := by
  apply History.verify_sound (p := prefix24p10u165) prefix24p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at165p24l10a18r65442 : Cell 165 802 24 10 18 false 65442 :=
  at165p24l10batch0Ok.1

theorem at165p24l10a18r65441 : Cell 165 802 24 10 18 false 65441 :=
  at165p24l10batch0Ok.2.1

theorem at165p24l10a18r65443 : Cell 165 802 24 10 18 false 65443 :=
  at165p24l10batch0Ok.2.2.1

theorem at165p24l10m18r65440 : Cell 165 802 24 10 18 true 65440 :=
  at165p24l10batch0Ok.2.2.2.1

theorem at165p24l10m18r65444 : Cell 165 802 24 10 18 true 65444 :=
  at165p24l10batch0Ok.2.2.2.2.1

theorem at165p24l10m18r65442 : Cell 165 802 24 10 18 true 65442 :=
  at165p24l10batch0Ok.2.2.2.2.2.1

theorem at165p24l10m18r65441 : Cell 165 802 24 10 18 true 65441 :=
  at165p24l10batch0Ok.2.2.2.2.2.2.1

theorem at165p24l10m18r65443 : Cell 165 802 24 10 18 true 65443 :=
  at165p24l10batch0Ok.2.2.2.2.2.2.2.1

private def at165p25l10batch0 : List Branch :=
  [⟨17, false, 65442, [], 0x0f79⟩,
   ⟨17, false, 65441, [], 0x0d7a⟩,
   ⟨17, false, 65443, [], 0x0d7a⟩,
   ⟨17, true, 65440, [], 0x0e7a⟩,
   ⟨17, true, 65444, [], 0x0d7b1470000013700000⟩,
   ⟨17, true, 65442, [], 0x0e7b13700000⟩,
   ⟨17, true, 65441, [], 0x0f7a⟩,
   ⟨17, true, 65443, [], 0x0c7d1770000016700000157000001470000013700000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p25l10batch0Ok : proved 165 802 25 10 at165p25l10batch0 := by
  apply History.verify_sound (p := prefix25p10u165) prefix25p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at165p25l10a18r65442 : Cell 165 802 25 10 18 false 65442 :=
  at165p25l10batch0Ok.1

theorem at165p25l10a18r65441 : Cell 165 802 25 10 18 false 65441 :=
  at165p25l10batch0Ok.2.1

theorem at165p25l10a18r65443 : Cell 165 802 25 10 18 false 65443 :=
  at165p25l10batch0Ok.2.2.1

theorem at165p25l10m18r65440 : Cell 165 802 25 10 18 true 65440 :=
  at165p25l10batch0Ok.2.2.2.1

theorem at165p25l10m18r65444 : Cell 165 802 25 10 18 true 65444 :=
  at165p25l10batch0Ok.2.2.2.2.1

theorem at165p25l10m18r65442 : Cell 165 802 25 10 18 true 65442 :=
  at165p25l10batch0Ok.2.2.2.2.2.1

theorem at165p25l10m18r65441 : Cell 165 802 25 10 18 true 65441 :=
  at165p25l10batch0Ok.2.2.2.2.2.2.1

theorem at165p25l10m18r65443 : Cell 165 802 25 10 18 true 65443 :=
  at165p25l10batch0Ok.2.2.2.2.2.2.2.1

private def at165p12l9batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0e79⟩,
   ⟨17, false, 65444, [], 0x0e79⟩,
   ⟨17, false, 65446, [], 0x0c79⟩,
   ⟨17, false, 65445, [], 0x0d79⟩,
   ⟨17, false, 65439, [], 0x0d79⟩,
   ⟨17, true, 65446, [], 0x0e78⟩,
   ⟨17, true, 65438, [], 0x0d79⟩,
   ⟨17, true, 65445, [], 0x0f79⟩,
   ⟨17, true, 65439, [], 0x0e7a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p12l9batch0Ok : proved 165 802 12 9 at165p12l9batch0 := by
  apply History.verify_sound (p := prefix12p9u165) prefix12p9u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at165p12l9a18r65440 : Cell 165 802 12 9 18 false 65440 :=
  at165p12l9batch0Ok.1

theorem at165p12l9a18r65444 : Cell 165 802 12 9 18 false 65444 :=
  at165p12l9batch0Ok.2.1

theorem at165p12l9a18r65446 : Cell 165 802 12 9 18 false 65446 :=
  at165p12l9batch0Ok.2.2.1

theorem at165p12l9a18r65445 : Cell 165 802 12 9 18 false 65445 :=
  at165p12l9batch0Ok.2.2.2.1

theorem at165p12l9a18r65439 : Cell 165 802 12 9 18 false 65439 :=
  at165p12l9batch0Ok.2.2.2.2.1

theorem at165p12l9m18r65446 : Cell 165 802 12 9 18 true 65446 :=
  at165p12l9batch0Ok.2.2.2.2.2.1

theorem at165p12l9m18r65438 : Cell 165 802 12 9 18 true 65438 :=
  at165p12l9batch0Ok.2.2.2.2.2.2.1

theorem at165p12l9m18r65445 : Cell 165 802 12 9 18 true 65445 :=
  at165p12l9batch0Ok.2.2.2.2.2.2.2.1

theorem at165p12l9m18r65439 : Cell 165 802 12 9 18 true 65439 :=
  at165p12l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at165p12l9a18r65442 : Cell 165 802 12 9 18 false 65442 :=
  (Cell.halves (i := 12) (l := 9) at165p24l10a18r65442 at165p25l10a18r65442)

theorem at165p12l9a18r65441 : Cell 165 802 12 9 18 false 65441 :=
  (Cell.halves (i := 12) (l := 9) at165p24l10a18r65441 at165p25l10a18r65441)

theorem at165p12l9a18r65443 : Cell 165 802 12 9 18 false 65443 :=
  (Cell.halves (i := 12) (l := 9) at165p24l10a18r65443 at165p25l10a18r65443)

theorem at165p12l9m18r65440 : Cell 165 802 12 9 18 true 65440 :=
  (Cell.halves (i := 12) (l := 9) at165p24l10m18r65440 at165p25l10m18r65440)

theorem at165p12l9m18r65444 : Cell 165 802 12 9 18 true 65444 :=
  (Cell.halves (i := 12) (l := 9) at165p24l10m18r65444 at165p25l10m18r65444)

theorem at165p12l9m18r65442 : Cell 165 802 12 9 18 true 65442 :=
  (Cell.halves (i := 12) (l := 9) at165p24l10m18r65442 at165p25l10m18r65442)

theorem at165p12l9m18r65441 : Cell 165 802 12 9 18 true 65441 :=
  (Cell.halves (i := 12) (l := 9) at165p24l10m18r65441 at165p25l10m18r65441)

theorem at165p12l9m18r65443 : Cell 165 802 12 9 18 true 65443 :=
  (Cell.halves (i := 12) (l := 9) at165p24l10m18r65443 at165p25l10m18r65443)

private def at165p26l10batch0 : List Branch :=
  [⟨17, false, 65443, [], 0x0e79⟩,
   ⟨17, true, 65444, [], 0x0f7a⟩,
   ⟨17, true, 65442, [], 0x0c7c157000001470000013700000⟩,
   ⟨17, true, 65441, [], 0x0f7a⟩,
   ⟨17, true, 65445, [], 0x0e7a⟩,
   ⟨17, true, 65443, [], 0x0e7b13700000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p26l10batch0Ok : proved 165 802 26 10 at165p26l10batch0 := by
  apply History.verify_sound (p := prefix26p10u165) prefix26p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at165p26l10a18r65443 : Cell 165 802 26 10 18 false 65443 :=
  at165p26l10batch0Ok.1

theorem at165p26l10m18r65444 : Cell 165 802 26 10 18 true 65444 :=
  at165p26l10batch0Ok.2.1

theorem at165p26l10m18r65442 : Cell 165 802 26 10 18 true 65442 :=
  at165p26l10batch0Ok.2.2.1

theorem at165p26l10m18r65441 : Cell 165 802 26 10 18 true 65441 :=
  at165p26l10batch0Ok.2.2.2.1

theorem at165p26l10m18r65445 : Cell 165 802 26 10 18 true 65445 :=
  at165p26l10batch0Ok.2.2.2.2.1

theorem at165p26l10m18r65443 : Cell 165 802 26 10 18 true 65443 :=
  at165p26l10batch0Ok.2.2.2.2.2.1

private def at165p27l10batch0 : List Branch :=
  [⟨17, false, 65443, [], 0x0d7a⟩,
   ⟨17, true, 65444, [], 0x0d7b13700000⟩,
   ⟨17, true, 65442, [], 0x0e7b1470000013700000⟩,
   ⟨17, true, 65441, [], 0x0e7a13700000⟩,
   ⟨17, true, 65445, [], 0x0e78⟩,
   ⟨17, true, 65443, [], 0x0e7b1470000013700000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p27l10batch0Ok : proved 165 802 27 10 at165p27l10batch0 := by
  apply History.verify_sound (p := prefix27p10u165) prefix27p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at165p27l10a18r65443 : Cell 165 802 27 10 18 false 65443 :=
  at165p27l10batch0Ok.1

theorem at165p27l10m18r65444 : Cell 165 802 27 10 18 true 65444 :=
  at165p27l10batch0Ok.2.1

theorem at165p27l10m18r65442 : Cell 165 802 27 10 18 true 65442 :=
  at165p27l10batch0Ok.2.2.1

theorem at165p27l10m18r65441 : Cell 165 802 27 10 18 true 65441 :=
  at165p27l10batch0Ok.2.2.2.1

theorem at165p27l10m18r65445 : Cell 165 802 27 10 18 true 65445 :=
  at165p27l10batch0Ok.2.2.2.2.1

theorem at165p27l10m18r65443 : Cell 165 802 27 10 18 true 65443 :=
  at165p27l10batch0Ok.2.2.2.2.2.1

private def at165p13l9batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0f77⟩,
   ⟨17, false, 65444, [], 0x0d7a⟩,
   ⟨17, false, 65442, [], 0x0e7a⟩,
   ⟨17, false, 65446, [], 0x0c7a⟩,
   ⟨17, false, 65441, [], 0x0e79⟩,
   ⟨17, false, 65445, [], 0x0d79⟩,
   ⟨17, false, 65439, [], 0x0d79⟩,
   ⟨17, true, 65440, [], 0x0f79⟩,
   ⟨17, true, 65446, [], 0x0e79⟩,
   ⟨17, true, 65438, [], 0x0d79⟩,
   ⟨17, true, 65439, [], 0x0f77⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p13l9batch0Ok : proved 165 802 13 9 at165p13l9batch0 := by
  apply History.verify_sound (p := prefix13p9u165) prefix13p9u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at165p13l9a18r65440 : Cell 165 802 13 9 18 false 65440 :=
  at165p13l9batch0Ok.1

theorem at165p13l9a18r65444 : Cell 165 802 13 9 18 false 65444 :=
  at165p13l9batch0Ok.2.1

theorem at165p13l9a18r65442 : Cell 165 802 13 9 18 false 65442 :=
  at165p13l9batch0Ok.2.2.1

theorem at165p13l9a18r65446 : Cell 165 802 13 9 18 false 65446 :=
  at165p13l9batch0Ok.2.2.2.1

theorem at165p13l9a18r65441 : Cell 165 802 13 9 18 false 65441 :=
  at165p13l9batch0Ok.2.2.2.2.1

theorem at165p13l9a18r65445 : Cell 165 802 13 9 18 false 65445 :=
  at165p13l9batch0Ok.2.2.2.2.2.1

theorem at165p13l9a18r65439 : Cell 165 802 13 9 18 false 65439 :=
  at165p13l9batch0Ok.2.2.2.2.2.2.1

theorem at165p13l9m18r65440 : Cell 165 802 13 9 18 true 65440 :=
  at165p13l9batch0Ok.2.2.2.2.2.2.2.1

theorem at165p13l9m18r65446 : Cell 165 802 13 9 18 true 65446 :=
  at165p13l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at165p13l9m18r65438 : Cell 165 802 13 9 18 true 65438 :=
  at165p13l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at165p13l9m18r65439 : Cell 165 802 13 9 18 true 65439 :=
  at165p13l9batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at165p13l9a18r65443 : Cell 165 802 13 9 18 false 65443 :=
  (Cell.halves (i := 13) (l := 9) at165p26l10a18r65443 at165p27l10a18r65443)

theorem at165p13l9m18r65444 : Cell 165 802 13 9 18 true 65444 :=
  (Cell.halves (i := 13) (l := 9) at165p26l10m18r65444 at165p27l10m18r65444)

theorem at165p13l9m18r65442 : Cell 165 802 13 9 18 true 65442 :=
  (Cell.halves (i := 13) (l := 9) at165p26l10m18r65442 at165p27l10m18r65442)

theorem at165p13l9m18r65441 : Cell 165 802 13 9 18 true 65441 :=
  (Cell.halves (i := 13) (l := 9) at165p26l10m18r65441 at165p27l10m18r65441)

theorem at165p13l9m18r65445 : Cell 165 802 13 9 18 true 65445 :=
  (Cell.halves (i := 13) (l := 9) at165p26l10m18r65445 at165p27l10m18r65445)

theorem at165p13l9m18r65443 : Cell 165 802 13 9 18 true 65443 :=
  (Cell.halves (i := 13) (l := 9) at165p26l10m18r65443 at165p27l10m18r65443)

private def at165p28l10batch0 : List Branch :=
  [⟨17, false, 65443, [], 0x0c7b1470000013700000⟩,
   ⟨17, true, 65444, [], 0x0e7a⟩,
   ⟨17, true, 65442, [], 0x0f7a⟩,
   ⟨17, true, 65441, [], 0x0e7a⟩,
   ⟨17, true, 65443, [], 0x0c7c157000001470000013700000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p28l10batch0Ok : proved 165 802 28 10 at165p28l10batch0 := by
  apply History.verify_sound (p := prefix28p10u165) prefix28p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at165p28l10a18r65443 : Cell 165 802 28 10 18 false 65443 :=
  at165p28l10batch0Ok.1

theorem at165p28l10m18r65444 : Cell 165 802 28 10 18 true 65444 :=
  at165p28l10batch0Ok.2.1

theorem at165p28l10m18r65442 : Cell 165 802 28 10 18 true 65442 :=
  at165p28l10batch0Ok.2.2.1

theorem at165p28l10m18r65441 : Cell 165 802 28 10 18 true 65441 :=
  at165p28l10batch0Ok.2.2.2.1

theorem at165p28l10m18r65443 : Cell 165 802 28 10 18 true 65443 :=
  at165p28l10batch0Ok.2.2.2.2.1

private def at165p29l10batch0 : List Branch :=
  [⟨17, false, 65443, [], 0x0d7a⟩,
   ⟨17, true, 65444, [], 0x0f79⟩,
   ⟨17, true, 65442, [], 0x0f7a13700000⟩,
   ⟨17, true, 65441, [], 0x0f79⟩,
   ⟨17, true, 65443, [], 0x0d7b13700000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p29l10batch0Ok : proved 165 802 29 10 at165p29l10batch0 := by
  apply History.verify_sound (p := prefix29p10u165) prefix29p10u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at165p29l10a18r65443 : Cell 165 802 29 10 18 false 65443 :=
  at165p29l10batch0Ok.1

theorem at165p29l10m18r65444 : Cell 165 802 29 10 18 true 65444 :=
  at165p29l10batch0Ok.2.1

theorem at165p29l10m18r65442 : Cell 165 802 29 10 18 true 65442 :=
  at165p29l10batch0Ok.2.2.1

theorem at165p29l10m18r65441 : Cell 165 802 29 10 18 true 65441 :=
  at165p29l10batch0Ok.2.2.2.1

theorem at165p29l10m18r65443 : Cell 165 802 29 10 18 true 65443 :=
  at165p29l10batch0Ok.2.2.2.2.1

private def at165p14l9batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0d79⟩,
   ⟨17, false, 65444, [], 0x0e79⟩,
   ⟨17, false, 65442, [], 0x0f79⟩,
   ⟨17, false, 65446, [], 0x0c79⟩,
   ⟨17, false, 65441, [], 0x0e79⟩,
   ⟨17, false, 65445, [], 0x0e77⟩,
   ⟨17, false, 65439, [], 0x0d78⟩,
   ⟨17, true, 65440, [], 0x0f78⟩,
   ⟨17, true, 65446, [], 0x0d79⟩,
   ⟨17, true, 65438, [], 0x0d78⟩,
   ⟨17, true, 65445, [], 0x0e79⟩,
   ⟨17, true, 65439, [], 0x0d79⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p14l9batch0Ok : proved 165 802 14 9 at165p14l9batch0 := by
  apply History.verify_sound (p := prefix14p9u165) prefix14p9u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at165p14l9a18r65440 : Cell 165 802 14 9 18 false 65440 :=
  at165p14l9batch0Ok.1

theorem at165p14l9a18r65444 : Cell 165 802 14 9 18 false 65444 :=
  at165p14l9batch0Ok.2.1

theorem at165p14l9a18r65442 : Cell 165 802 14 9 18 false 65442 :=
  at165p14l9batch0Ok.2.2.1

theorem at165p14l9a18r65446 : Cell 165 802 14 9 18 false 65446 :=
  at165p14l9batch0Ok.2.2.2.1

theorem at165p14l9a18r65441 : Cell 165 802 14 9 18 false 65441 :=
  at165p14l9batch0Ok.2.2.2.2.1

theorem at165p14l9a18r65445 : Cell 165 802 14 9 18 false 65445 :=
  at165p14l9batch0Ok.2.2.2.2.2.1

theorem at165p14l9a18r65439 : Cell 165 802 14 9 18 false 65439 :=
  at165p14l9batch0Ok.2.2.2.2.2.2.1

theorem at165p14l9m18r65440 : Cell 165 802 14 9 18 true 65440 :=
  at165p14l9batch0Ok.2.2.2.2.2.2.2.1

theorem at165p14l9m18r65446 : Cell 165 802 14 9 18 true 65446 :=
  at165p14l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at165p14l9m18r65438 : Cell 165 802 14 9 18 true 65438 :=
  at165p14l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at165p14l9m18r65445 : Cell 165 802 14 9 18 true 65445 :=
  at165p14l9batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at165p14l9m18r65439 : Cell 165 802 14 9 18 true 65439 :=
  at165p14l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at165p14l9a18r65443 : Cell 165 802 14 9 18 false 65443 :=
  (Cell.halves (i := 14) (l := 9) at165p28l10a18r65443 at165p29l10a18r65443)

theorem at165p14l9m18r65444 : Cell 165 802 14 9 18 true 65444 :=
  (Cell.halves (i := 14) (l := 9) at165p28l10m18r65444 at165p29l10m18r65444)

theorem at165p14l9m18r65442 : Cell 165 802 14 9 18 true 65442 :=
  (Cell.halves (i := 14) (l := 9) at165p28l10m18r65442 at165p29l10m18r65442)

theorem at165p14l9m18r65441 : Cell 165 802 14 9 18 true 65441 :=
  (Cell.halves (i := 14) (l := 9) at165p28l10m18r65441 at165p29l10m18r65441)

theorem at165p14l9m18r65443 : Cell 165 802 14 9 18 true 65443 :=
  (Cell.halves (i := 14) (l := 9) at165p28l10m18r65443 at165p29l10m18r65443)

end CollatzLocal.Narrow.TwinClaim
end
