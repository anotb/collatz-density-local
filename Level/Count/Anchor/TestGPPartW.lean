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
public import Level.Count.Angles.PrefixCP
public import Level.Count.Angles.PrefixCQ
public import Level.Count.Angles.PrefixAZ
public import Level.Count.Angles.PrefixY

/-! # The unmarked estimate at binary skip 197 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at197p24l10batch0 : List Branch :=
  [⟨17, true, 65424, [], 0x0e8e⟩,
   ⟨17, true, 65426, [], 0x0f8e⟩,
   ⟨17, true, 65425, [], 0x0e8f1485000013850000⟩,
   ⟨17, true, 65427, [], 0x0e8f13850000⟩,
   ⟨17, true, 65423, [], 0x0f8c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p24l10batch0Ok : proved 197 823 24 10 at197p24l10batch0 := by
  apply History.verify_sound (p := prefix24p10u197) prefix24p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at197p24l10m18r65424 : Cell 197 823 24 10 18 true 65424 :=
  at197p24l10batch0Ok.1

theorem at197p24l10m18r65426 : Cell 197 823 24 10 18 true 65426 :=
  at197p24l10batch0Ok.2.1

theorem at197p24l10m18r65425 : Cell 197 823 24 10 18 true 65425 :=
  at197p24l10batch0Ok.2.2.1

theorem at197p24l10m18r65427 : Cell 197 823 24 10 18 true 65427 :=
  at197p24l10batch0Ok.2.2.2.1

theorem at197p24l10m18r65423 : Cell 197 823 24 10 18 true 65423 :=
  at197p24l10batch0Ok.2.2.2.2.1

private def at197p25l10batch0 : List Branch :=
  [⟨17, true, 65424, [], 0x0f8d⟩,
   ⟨17, true, 65426, [], 0x0e8f13850000⟩,
   ⟨17, true, 65425, [], 0x0e8e⟩,
   ⟨17, true, 65427, [], 0x0e8e⟩,
   ⟨17, true, 65423, [], 0x0e8e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p25l10batch0Ok : proved 197 823 25 10 at197p25l10batch0 := by
  apply History.verify_sound (p := prefix25p10u197) prefix25p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at197p25l10m18r65424 : Cell 197 823 25 10 18 true 65424 :=
  at197p25l10batch0Ok.1

theorem at197p25l10m18r65426 : Cell 197 823 25 10 18 true 65426 :=
  at197p25l10batch0Ok.2.1

theorem at197p25l10m18r65425 : Cell 197 823 25 10 18 true 65425 :=
  at197p25l10batch0Ok.2.2.1

theorem at197p25l10m18r65427 : Cell 197 823 25 10 18 true 65427 :=
  at197p25l10batch0Ok.2.2.2.1

theorem at197p25l10m18r65423 : Cell 197 823 25 10 18 true 65423 :=
  at197p25l10batch0Ok.2.2.2.2.1

private def at197p12l9batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0e8e⟩,
   ⟨17, false, 65428, [], 0x0d8e⟩,
   ⟨17, false, 65426, [], 0x0e8e⟩,
   ⟨17, false, 65422, [], 0x0d8e⟩,
   ⟨17, false, 65425, [], 0x0f8d⟩,
   ⟨17, false, 65427, [], 0x0e8d⟩,
   ⟨17, false, 65423, [], 0x0e8d⟩,
   ⟨17, true, 65428, [], 0x0e8d⟩,
   ⟨17, true, 65422, [], 0x0e8d⟩,
   ⟨17, true, 65429, [], 0x0d8d⟩,
   ⟨17, true, 65421, [], 0x0d8d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p12l9batch0Ok : proved 197 823 12 9 at197p12l9batch0 := by
  apply History.verify_sound (p := prefix12p9u197) prefix12p9u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at197p12l9a18r65424 : Cell 197 823 12 9 18 false 65424 :=
  at197p12l9batch0Ok.1

theorem at197p12l9a18r65428 : Cell 197 823 12 9 18 false 65428 :=
  at197p12l9batch0Ok.2.1

theorem at197p12l9a18r65426 : Cell 197 823 12 9 18 false 65426 :=
  at197p12l9batch0Ok.2.2.1

theorem at197p12l9a18r65422 : Cell 197 823 12 9 18 false 65422 :=
  at197p12l9batch0Ok.2.2.2.1

theorem at197p12l9a18r65425 : Cell 197 823 12 9 18 false 65425 :=
  at197p12l9batch0Ok.2.2.2.2.1

theorem at197p12l9a18r65427 : Cell 197 823 12 9 18 false 65427 :=
  at197p12l9batch0Ok.2.2.2.2.2.1

theorem at197p12l9a18r65423 : Cell 197 823 12 9 18 false 65423 :=
  at197p12l9batch0Ok.2.2.2.2.2.2.1

theorem at197p12l9m18r65428 : Cell 197 823 12 9 18 true 65428 :=
  at197p12l9batch0Ok.2.2.2.2.2.2.2.1

theorem at197p12l9m18r65422 : Cell 197 823 12 9 18 true 65422 :=
  at197p12l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at197p12l9m18r65429 : Cell 197 823 12 9 18 true 65429 :=
  at197p12l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at197p12l9m18r65421 : Cell 197 823 12 9 18 true 65421 :=
  at197p12l9batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at197p12l9m18r65424 : Cell 197 823 12 9 18 true 65424 :=
  (Cell.halves (i := 12) (l := 9) at197p24l10m18r65424 at197p25l10m18r65424)

theorem at197p12l9m18r65426 : Cell 197 823 12 9 18 true 65426 :=
  (Cell.halves (i := 12) (l := 9) at197p24l10m18r65426 at197p25l10m18r65426)

theorem at197p12l9m18r65425 : Cell 197 823 12 9 18 true 65425 :=
  (Cell.halves (i := 12) (l := 9) at197p24l10m18r65425 at197p25l10m18r65425)

theorem at197p12l9m18r65427 : Cell 197 823 12 9 18 true 65427 :=
  (Cell.halves (i := 12) (l := 9) at197p24l10m18r65427 at197p25l10m18r65427)

theorem at197p12l9m18r65423 : Cell 197 823 12 9 18 true 65423 :=
  (Cell.halves (i := 12) (l := 9) at197p24l10m18r65423 at197p25l10m18r65423)

private def at197p26l10batch0 : List Branch :=
  [⟨17, false, 65425, [], 0x0e8c⟩,
   ⟨17, true, 65425, [], 0x0e8e⟩,
   ⟨17, true, 65427, [], 0x0e8e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p26l10batch0Ok : proved 197 823 26 10 at197p26l10batch0 := by
  apply History.verify_sound (p := prefix26p10u197) prefix26p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at197p26l10a18r65425 : Cell 197 823 26 10 18 false 65425 :=
  at197p26l10batch0Ok.1

theorem at197p26l10m18r65425 : Cell 197 823 26 10 18 true 65425 :=
  at197p26l10batch0Ok.2.1

theorem at197p26l10m18r65427 : Cell 197 823 26 10 18 true 65427 :=
  at197p26l10batch0Ok.2.2.1

private def at197p27l10batch0 : List Branch :=
  [⟨17, false, 65425, [], 0x0d8e⟩,
   ⟨17, true, 65425, [], 0x0f8d⟩,
   ⟨17, true, 65427, [], 0x0e8d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p27l10batch0Ok : proved 197 823 27 10 at197p27l10batch0 := by
  apply History.verify_sound (p := prefix27p10u197) prefix27p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at197p27l10a18r65425 : Cell 197 823 27 10 18 false 65425 :=
  at197p27l10batch0Ok.1

theorem at197p27l10m18r65425 : Cell 197 823 27 10 18 true 65425 :=
  at197p27l10batch0Ok.2.1

theorem at197p27l10m18r65427 : Cell 197 823 27 10 18 true 65427 :=
  at197p27l10batch0Ok.2.2.1

private def at197p13l9batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0e8d⟩,
   ⟨17, false, 65428, [], 0x0d8d⟩,
   ⟨17, false, 65426, [], 0x0e8d⟩,
   ⟨17, false, 65422, [], 0x0d8d⟩,
   ⟨17, false, 65427, [], 0x0e8c⟩,
   ⟨17, false, 65423, [], 0x0e8c⟩,
   ⟨17, true, 65424, [], 0x0e8e⟩,
   ⟨17, true, 65428, [], 0x0e8d⟩,
   ⟨17, true, 65426, [], 0x0f8e⟩,
   ⟨17, true, 65422, [], 0x0d8e⟩,
   ⟨17, true, 65429, [], 0x0d8e⟩,
   ⟨17, true, 65421, [], 0x0d8d⟩,
   ⟨17, true, 65423, [], 0x0e8d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p13l9batch0Ok : proved 197 823 13 9 at197p13l9batch0 := by
  apply History.verify_sound (p := prefix13p9u197) prefix13p9u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at197p13l9a18r65424 : Cell 197 823 13 9 18 false 65424 :=
  at197p13l9batch0Ok.1

theorem at197p13l9a18r65428 : Cell 197 823 13 9 18 false 65428 :=
  at197p13l9batch0Ok.2.1

theorem at197p13l9a18r65426 : Cell 197 823 13 9 18 false 65426 :=
  at197p13l9batch0Ok.2.2.1

theorem at197p13l9a18r65422 : Cell 197 823 13 9 18 false 65422 :=
  at197p13l9batch0Ok.2.2.2.1

theorem at197p13l9a18r65427 : Cell 197 823 13 9 18 false 65427 :=
  at197p13l9batch0Ok.2.2.2.2.1

theorem at197p13l9a18r65423 : Cell 197 823 13 9 18 false 65423 :=
  at197p13l9batch0Ok.2.2.2.2.2.1

theorem at197p13l9m18r65424 : Cell 197 823 13 9 18 true 65424 :=
  at197p13l9batch0Ok.2.2.2.2.2.2.1

theorem at197p13l9m18r65428 : Cell 197 823 13 9 18 true 65428 :=
  at197p13l9batch0Ok.2.2.2.2.2.2.2.1

theorem at197p13l9m18r65426 : Cell 197 823 13 9 18 true 65426 :=
  at197p13l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at197p13l9m18r65422 : Cell 197 823 13 9 18 true 65422 :=
  at197p13l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at197p13l9m18r65429 : Cell 197 823 13 9 18 true 65429 :=
  at197p13l9batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at197p13l9m18r65421 : Cell 197 823 13 9 18 true 65421 :=
  at197p13l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at197p13l9m18r65423 : Cell 197 823 13 9 18 true 65423 :=
  at197p13l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at197p13l9a18r65425 : Cell 197 823 13 9 18 false 65425 :=
  (Cell.halves (i := 13) (l := 9) at197p26l10a18r65425 at197p27l10a18r65425)

theorem at197p13l9m18r65425 : Cell 197 823 13 9 18 true 65425 :=
  (Cell.halves (i := 13) (l := 9) at197p26l10m18r65425 at197p27l10m18r65425)

theorem at197p13l9m18r65427 : Cell 197 823 13 9 18 true 65427 :=
  (Cell.halves (i := 13) (l := 9) at197p26l10m18r65427 at197p27l10m18r65427)

private def at197p28l10batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0d8e⟩,
   ⟨17, false, 65428, [], 0x0c8e⟩,
   ⟨17, false, 65426, [], 0x0d8e⟩,
   ⟨17, true, 65426, [], 0x0f8d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p28l10batch0Ok : proved 197 823 28 10 at197p28l10batch0 := by
  apply History.verify_sound (p := prefix28p10u197) prefix28p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at197p28l10a18r65424 : Cell 197 823 28 10 18 false 65424 :=
  at197p28l10batch0Ok.1

theorem at197p28l10a18r65428 : Cell 197 823 28 10 18 false 65428 :=
  at197p28l10batch0Ok.2.1

theorem at197p28l10a18r65426 : Cell 197 823 28 10 18 false 65426 :=
  at197p28l10batch0Ok.2.2.1

theorem at197p28l10m18r65426 : Cell 197 823 28 10 18 true 65426 :=
  at197p28l10batch0Ok.2.2.2.1

private def at197p29l10batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0c8f13840000⟩,
   ⟨17, false, 65428, [], 0x0e89⟩,
   ⟨17, false, 65426, [], 0x0c8f1484000013840000⟩,
   ⟨17, true, 65426, [], 0x0e8e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p29l10batch0Ok : proved 197 823 29 10 at197p29l10batch0 := by
  apply History.verify_sound (p := prefix29p10u197) prefix29p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at197p29l10a18r65424 : Cell 197 823 29 10 18 false 65424 :=
  at197p29l10batch0Ok.1

theorem at197p29l10a18r65428 : Cell 197 823 29 10 18 false 65428 :=
  at197p29l10batch0Ok.2.1

theorem at197p29l10a18r65426 : Cell 197 823 29 10 18 false 65426 :=
  at197p29l10batch0Ok.2.2.1

theorem at197p29l10m18r65426 : Cell 197 823 29 10 18 true 65426 :=
  at197p29l10batch0Ok.2.2.2.1

private def at197p14l9batch0 : List Branch :=
  [⟨17, true, 65424, [], 0x0f8d⟩,
   ⟨17, true, 65428, [], 0x0d8e⟩,
   ⟨17, true, 65425, [], 0x0e8e⟩,
   ⟨17, true, 65427, [], 0x0e8e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p14l9batch0Ok : proved 197 823 14 9 at197p14l9batch0 := by
  apply History.verify_sound (p := prefix14p9u197) prefix14p9u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at197p14l9m18r65424 : Cell 197 823 14 9 18 true 65424 :=
  at197p14l9batch0Ok.1

theorem at197p14l9m18r65428 : Cell 197 823 14 9 18 true 65428 :=
  at197p14l9batch0Ok.2.1

theorem at197p14l9m18r65425 : Cell 197 823 14 9 18 true 65425 :=
  at197p14l9batch0Ok.2.2.1

theorem at197p14l9m18r65427 : Cell 197 823 14 9 18 true 65427 :=
  at197p14l9batch0Ok.2.2.2.1

theorem at197p14l9a18r65424 : Cell 197 823 14 9 18 false 65424 :=
  (Cell.halves (i := 14) (l := 9) at197p28l10a18r65424 at197p29l10a18r65424)

theorem at197p14l9a18r65428 : Cell 197 823 14 9 18 false 65428 :=
  (Cell.halves (i := 14) (l := 9) at197p28l10a18r65428 at197p29l10a18r65428)

theorem at197p14l9a18r65426 : Cell 197 823 14 9 18 false 65426 :=
  (Cell.halves (i := 14) (l := 9) at197p28l10a18r65426 at197p29l10a18r65426)

theorem at197p14l9m18r65426 : Cell 197 823 14 9 18 true 65426 :=
  (Cell.halves (i := 14) (l := 9) at197p28l10m18r65426 at197p29l10m18r65426)

private def at197p30l10batch0 : List Branch :=
  [⟨17, true, 65426, [], 0x0e8e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p30l10batch0Ok : proved 197 823 30 10 at197p30l10batch0 := by
  apply History.verify_sound (p := prefix30p10u197) prefix30p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at197p30l10m18r65426 : Cell 197 823 30 10 18 true 65426 :=
  at197p30l10batch0Ok.1

private def at197p31l10batch0 : List Branch :=
  [⟨17, true, 65426, [], 0x0d8f13840000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p31l10batch0Ok : proved 197 823 31 10 at197p31l10batch0 := by
  apply History.verify_sound (p := prefix31p10u197) prefix31p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at197p31l10m18r65426 : Cell 197 823 31 10 18 true 65426 :=
  at197p31l10batch0Ok.1

private def at197p15l9batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0d8d⟩,
   ⟨17, false, 65428, [], 0x0c8e⟩,
   ⟨17, false, 65426, [], 0x0d8d⟩,
   ⟨17, true, 65424, [], 0x108c⟩,
   ⟨17, true, 65428, [], 0x0e8c⟩,
   ⟨17, true, 65425, [], 0x0f8d⟩,
   ⟨17, true, 65427, [], 0x0e8d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p15l9batch0Ok : proved 197 823 15 9 at197p15l9batch0 := by
  apply History.verify_sound (p := prefix15p9u197) prefix15p9u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at197p15l9a18r65424 : Cell 197 823 15 9 18 false 65424 :=
  at197p15l9batch0Ok.1

theorem at197p15l9a18r65428 : Cell 197 823 15 9 18 false 65428 :=
  at197p15l9batch0Ok.2.1

theorem at197p15l9a18r65426 : Cell 197 823 15 9 18 false 65426 :=
  at197p15l9batch0Ok.2.2.1

theorem at197p15l9m18r65424 : Cell 197 823 15 9 18 true 65424 :=
  at197p15l9batch0Ok.2.2.2.1

theorem at197p15l9m18r65428 : Cell 197 823 15 9 18 true 65428 :=
  at197p15l9batch0Ok.2.2.2.2.1

theorem at197p15l9m18r65425 : Cell 197 823 15 9 18 true 65425 :=
  at197p15l9batch0Ok.2.2.2.2.2.1

theorem at197p15l9m18r65427 : Cell 197 823 15 9 18 true 65427 :=
  at197p15l9batch0Ok.2.2.2.2.2.2.1

theorem at197p15l9m18r65426 : Cell 197 823 15 9 18 true 65426 :=
  (Cell.halves (i := 15) (l := 9) at197p30l10m18r65426 at197p31l10m18r65426)

private def at197p7l8batch0 : List Branch :=
  [⟨17, false, 65422, [], 0x0e8c⟩,
   ⟨17, false, 65425, [], 0x0f8d⟩,
   ⟨17, false, 65427, [], 0x0e8d⟩,
   ⟨17, false, 65423, [], 0x0e8d⟩,
   ⟨17, true, 65422, [], 0x0e8c⟩,
   ⟨17, true, 65429, [], 0x0e8c⟩,
   ⟨17, true, 65421, [], 0x0e8b⟩,
   ⟨17, true, 65423, [], 0x0f8d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p7l8batch0Ok : proved 197 823 7 8 at197p7l8batch0 := by
  apply History.verify_sound (p := prefix7p8u197) prefix7p8u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at197p7l8a18r65422 : Cell 197 823 7 8 18 false 65422 :=
  at197p7l8batch0Ok.1

theorem at197p7l8a18r65425 : Cell 197 823 7 8 18 false 65425 :=
  at197p7l8batch0Ok.2.1

theorem at197p7l8a18r65427 : Cell 197 823 7 8 18 false 65427 :=
  at197p7l8batch0Ok.2.2.1

theorem at197p7l8a18r65423 : Cell 197 823 7 8 18 false 65423 :=
  at197p7l8batch0Ok.2.2.2.1

theorem at197p7l8m18r65422 : Cell 197 823 7 8 18 true 65422 :=
  at197p7l8batch0Ok.2.2.2.2.1

theorem at197p7l8m18r65429 : Cell 197 823 7 8 18 true 65429 :=
  at197p7l8batch0Ok.2.2.2.2.2.1

theorem at197p7l8m18r65421 : Cell 197 823 7 8 18 true 65421 :=
  at197p7l8batch0Ok.2.2.2.2.2.2.1

theorem at197p7l8m18r65423 : Cell 197 823 7 8 18 true 65423 :=
  at197p7l8batch0Ok.2.2.2.2.2.2.2.1

theorem at197p7l8a18r65424 : Cell 197 823 7 8 18 false 65424 :=
  (Cell.halves (i := 7) (l := 8) at197p14l9a18r65424 at197p15l9a18r65424)

theorem at197p7l8a18r65428 : Cell 197 823 7 8 18 false 65428 :=
  (Cell.halves (i := 7) (l := 8) at197p14l9a18r65428 at197p15l9a18r65428)

theorem at197p7l8a18r65426 : Cell 197 823 7 8 18 false 65426 :=
  (Cell.halves (i := 7) (l := 8) at197p14l9a18r65426 at197p15l9a18r65426)

theorem at197p7l8m18r65424 : Cell 197 823 7 8 18 true 65424 :=
  (Cell.halves (i := 7) (l := 8) at197p14l9m18r65424 at197p15l9m18r65424)

theorem at197p7l8m18r65428 : Cell 197 823 7 8 18 true 65428 :=
  (Cell.halves (i := 7) (l := 8) at197p14l9m18r65428 at197p15l9m18r65428)

theorem at197p7l8m18r65426 : Cell 197 823 7 8 18 true 65426 :=
  (Cell.halves (i := 7) (l := 8) at197p14l9m18r65426 at197p15l9m18r65426)

theorem at197p7l8m18r65425 : Cell 197 823 7 8 18 true 65425 :=
  (Cell.halves (i := 7) (l := 8) at197p14l9m18r65425 at197p15l9m18r65425)

theorem at197p7l8m18r65427 : Cell 197 823 7 8 18 true 65427 :=
  (Cell.halves (i := 7) (l := 8) at197p14l9m18r65427 at197p15l9m18r65427)

end CollatzLocal.Narrow.TwinClaim
end
