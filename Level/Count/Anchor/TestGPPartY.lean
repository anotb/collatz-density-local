module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixCD
public import Level.Count.Angles.PrefixCE
public import Level.Count.Angles.PrefixCG
public import Level.Count.Angles.PrefixBQ
public import Level.Count.Angles.PrefixAD
public import Level.Count.Angles.PrefixCY
public import Level.Count.Angles.PrefixCZ
public import Level.Count.Angles.PrefixAH
public import Level.Count.Angles.PrefixDJ
public import Level.Count.Angles.PrefixDG
public import Level.Count.Angles.PrefixAM
public import Level.Count.Angles.PrefixAP
public import Level.Count.Angles.PrefixN

/-! # The unmarked estimate at binary skip 197 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at197p32l10batch0 : List Branch :=
  [⟨17, true, 65425, [], 0x0e8e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p32l10batch0Ok : proved 197 823 32 10 at197p32l10batch0 := by
  apply History.verify_sound (p := prefix32p10u197) prefix32p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at197p32l10m18r65425 : Cell 197 823 32 10 18 true 65425 :=
  at197p32l10batch0Ok.1

private def at197p33l10batch0 : List Branch :=
  [⟨17, true, 65425, [], 0x0f8c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p33l10batch0Ok : proved 197 823 33 10 at197p33l10batch0 := by
  apply History.verify_sound (p := prefix33p10u197) prefix33p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at197p33l10m18r65425 : Cell 197 823 33 10 18 true 65425 :=
  at197p33l10batch0Ok.1

private def at197p16l9batch0 : List Branch :=
  [⟨17, false, 65425, [], 0x0d8d⟩,
   ⟨17, false, 65427, [], 0x0d8d⟩,
   ⟨17, true, 65426, [], 0x0e8e⟩,
   ⟨17, true, 65427, [], 0x0f8c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p16l9batch0Ok : proved 197 823 16 9 at197p16l9batch0 := by
  apply History.verify_sound (p := prefix16p9u197) prefix16p9u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at197p16l9a18r65425 : Cell 197 823 16 9 18 false 65425 :=
  at197p16l9batch0Ok.1

theorem at197p16l9a18r65427 : Cell 197 823 16 9 18 false 65427 :=
  at197p16l9batch0Ok.2.1

theorem at197p16l9m18r65426 : Cell 197 823 16 9 18 true 65426 :=
  at197p16l9batch0Ok.2.2.1

theorem at197p16l9m18r65427 : Cell 197 823 16 9 18 true 65427 :=
  at197p16l9batch0Ok.2.2.2.1

theorem at197p16l9m18r65425 : Cell 197 823 16 9 18 true 65425 :=
  (Cell.halves (i := 16) (l := 9) at197p32l10m18r65425 at197p33l10m18r65425)

private def at197p17l9batch0 : List Branch :=
  [⟨17, false, 65425, [], 0x0e8b⟩,
   ⟨17, false, 65427, [], 0x0e8b⟩,
   ⟨17, true, 65426, [], 0x0e8d⟩,
   ⟨17, true, 65425, [], 0x0e8e⟩,
   ⟨17, true, 65427, [], 0x0d8e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p17l9batch0Ok : proved 197 823 17 9 at197p17l9batch0 := by
  apply History.verify_sound (p := prefix17p9u197) prefix17p9u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at197p17l9a18r65425 : Cell 197 823 17 9 18 false 65425 :=
  at197p17l9batch0Ok.1

theorem at197p17l9a18r65427 : Cell 197 823 17 9 18 false 65427 :=
  at197p17l9batch0Ok.2.1

theorem at197p17l9m18r65426 : Cell 197 823 17 9 18 true 65426 :=
  at197p17l9batch0Ok.2.2.1

theorem at197p17l9m18r65425 : Cell 197 823 17 9 18 true 65425 :=
  at197p17l9batch0Ok.2.2.2.1

theorem at197p17l9m18r65427 : Cell 197 823 17 9 18 true 65427 :=
  at197p17l9batch0Ok.2.2.2.2.1

private def at197p8l8batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0e8d⟩,
   ⟨17, false, 65428, [], 0x0d8d⟩,
   ⟨17, false, 65426, [], 0x0e8d⟩,
   ⟨17, false, 65430, [], 0x1184⟩,
   ⟨17, false, 65422, [], 0x0d8d⟩,
   ⟨17, false, 65429, [], 0x0c8d⟩,
   ⟨17, false, 65421, [], 0x0c8d⟩,
   ⟨17, false, 65423, [], 0x0f8a⟩,
   ⟨17, true, 65424, [], 0x0f8d⟩,
   ⟨17, true, 65428, [], 0x0e8d⟩,
   ⟨17, true, 65430, [], 0x0d8c⟩,
   ⟨17, true, 65422, [], 0x0d8d⟩,
   ⟨17, true, 65429, [], 0x0d8d⟩,
   ⟨17, true, 65421, [], 0x0d8d⟩,
   ⟨17, true, 65423, [], 0x0f8c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p8l8batch0Ok : proved 197 823 8 8 at197p8l8batch0 := by
  apply History.verify_sound (p := prefix8p8u197) prefix8p8u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at197p8l8a18r65424 : Cell 197 823 8 8 18 false 65424 :=
  at197p8l8batch0Ok.1

theorem at197p8l8a18r65428 : Cell 197 823 8 8 18 false 65428 :=
  at197p8l8batch0Ok.2.1

theorem at197p8l8a18r65426 : Cell 197 823 8 8 18 false 65426 :=
  at197p8l8batch0Ok.2.2.1

theorem at197p8l8a18r65430 : Cell 197 823 8 8 18 false 65430 :=
  at197p8l8batch0Ok.2.2.2.1

theorem at197p8l8a18r65422 : Cell 197 823 8 8 18 false 65422 :=
  at197p8l8batch0Ok.2.2.2.2.1

theorem at197p8l8a18r65429 : Cell 197 823 8 8 18 false 65429 :=
  at197p8l8batch0Ok.2.2.2.2.2.1

theorem at197p8l8a18r65421 : Cell 197 823 8 8 18 false 65421 :=
  at197p8l8batch0Ok.2.2.2.2.2.2.1

theorem at197p8l8a18r65423 : Cell 197 823 8 8 18 false 65423 :=
  at197p8l8batch0Ok.2.2.2.2.2.2.2.1

theorem at197p8l8m18r65424 : Cell 197 823 8 8 18 true 65424 :=
  at197p8l8batch0Ok.2.2.2.2.2.2.2.2.1

theorem at197p8l8m18r65428 : Cell 197 823 8 8 18 true 65428 :=
  at197p8l8batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at197p8l8m18r65430 : Cell 197 823 8 8 18 true 65430 :=
  at197p8l8batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at197p8l8m18r65422 : Cell 197 823 8 8 18 true 65422 :=
  at197p8l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at197p8l8m18r65429 : Cell 197 823 8 8 18 true 65429 :=
  at197p8l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at197p8l8m18r65421 : Cell 197 823 8 8 18 true 65421 :=
  at197p8l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at197p8l8m18r65423 : Cell 197 823 8 8 18 true 65423 :=
  at197p8l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at197p8l8a18r65425 : Cell 197 823 8 8 18 false 65425 :=
  (Cell.halves (i := 8) (l := 8) at197p16l9a18r65425 at197p17l9a18r65425)

theorem at197p8l8a18r65427 : Cell 197 823 8 8 18 false 65427 :=
  (Cell.halves (i := 8) (l := 8) at197p16l9a18r65427 at197p17l9a18r65427)

theorem at197p8l8m18r65426 : Cell 197 823 8 8 18 true 65426 :=
  (Cell.halves (i := 8) (l := 8) at197p16l9m18r65426 at197p17l9m18r65426)

theorem at197p8l8m18r65425 : Cell 197 823 8 8 18 true 65425 :=
  (Cell.halves (i := 8) (l := 8) at197p16l9m18r65425 at197p17l9m18r65425)

theorem at197p8l8m18r65427 : Cell 197 823 8 8 18 true 65427 :=
  (Cell.halves (i := 8) (l := 8) at197p16l9m18r65427 at197p17l9m18r65427)

private def at197p18l9batch0 : List Branch :=
  [⟨17, true, 65426, [], 0x0e8d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p18l9batch0Ok : proved 197 823 18 9 at197p18l9batch0 := by
  apply History.verify_sound (p := prefix18p9u197) prefix18p9u197Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at197p18l9m18r65426 : Cell 197 823 18 9 18 true 65426 :=
  at197p18l9batch0Ok.1

private def at197p19l9batch0 : List Branch :=
  [⟨17, true, 65426, [], 0x0e8c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p19l9batch0Ok : proved 197 823 19 9 at197p19l9batch0 := by
  apply History.verify_sound (p := prefix19p9u197) prefix19p9u197Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at197p19l9m18r65426 : Cell 197 823 19 9 18 true 65426 :=
  at197p19l9batch0Ok.1

private def at197p9l8batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0e8c⟩,
   ⟨17, false, 65428, [], 0x0d8c⟩,
   ⟨17, false, 65426, [], 0x0e8c⟩,
   ⟨17, false, 65430, [], 0x0f84⟩,
   ⟨17, false, 65422, [], 0x0d8b⟩,
   ⟨17, false, 65425, [], 0x0d8d⟩,
   ⟨17, false, 65429, [], 0x0c8b⟩,
   ⟨17, false, 65421, [], 0x0c8c⟩,
   ⟨17, false, 65427, [], 0x0d8d⟩,
   ⟨17, false, 65423, [], 0x0d8d⟩,
   ⟨17, true, 65424, [], 0x0f8c⟩,
   ⟨17, true, 65428, [], 0x0e8c⟩,
   ⟨17, true, 65430, [], 0x0c8d⟩,
   ⟨17, true, 65422, [], 0x0e8b⟩,
   ⟨17, true, 65425, [], 0x0f8d⟩,
   ⟨17, true, 65429, [], 0x0d8d⟩,
   ⟨17, true, 65421, [], 0x0d8c⟩,
   ⟨17, true, 65427, [], 0x0e8d⟩,
   ⟨17, true, 65423, [], 0x0e8d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p9l8batch0Ok : proved 197 823 9 8 at197p9l8batch0 := by
  apply History.verify_sound (p := prefix9p8u197) prefix9p8u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at197p9l8a18r65424 : Cell 197 823 9 8 18 false 65424 :=
  at197p9l8batch0Ok.1

theorem at197p9l8a18r65428 : Cell 197 823 9 8 18 false 65428 :=
  at197p9l8batch0Ok.2.1

theorem at197p9l8a18r65426 : Cell 197 823 9 8 18 false 65426 :=
  at197p9l8batch0Ok.2.2.1

theorem at197p9l8a18r65430 : Cell 197 823 9 8 18 false 65430 :=
  at197p9l8batch0Ok.2.2.2.1

theorem at197p9l8a18r65422 : Cell 197 823 9 8 18 false 65422 :=
  at197p9l8batch0Ok.2.2.2.2.1

theorem at197p9l8a18r65425 : Cell 197 823 9 8 18 false 65425 :=
  at197p9l8batch0Ok.2.2.2.2.2.1

theorem at197p9l8a18r65429 : Cell 197 823 9 8 18 false 65429 :=
  at197p9l8batch0Ok.2.2.2.2.2.2.1

theorem at197p9l8a18r65421 : Cell 197 823 9 8 18 false 65421 :=
  at197p9l8batch0Ok.2.2.2.2.2.2.2.1

theorem at197p9l8a18r65427 : Cell 197 823 9 8 18 false 65427 :=
  at197p9l8batch0Ok.2.2.2.2.2.2.2.2.1

theorem at197p9l8a18r65423 : Cell 197 823 9 8 18 false 65423 :=
  at197p9l8batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at197p9l8m18r65424 : Cell 197 823 9 8 18 true 65424 :=
  at197p9l8batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at197p9l8m18r65428 : Cell 197 823 9 8 18 true 65428 :=
  at197p9l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at197p9l8m18r65430 : Cell 197 823 9 8 18 true 65430 :=
  at197p9l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at197p9l8m18r65422 : Cell 197 823 9 8 18 true 65422 :=
  at197p9l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at197p9l8m18r65425 : Cell 197 823 9 8 18 true 65425 :=
  at197p9l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at197p9l8m18r65429 : Cell 197 823 9 8 18 true 65429 :=
  at197p9l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at197p9l8m18r65421 : Cell 197 823 9 8 18 true 65421 :=
  at197p9l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at197p9l8m18r65427 : Cell 197 823 9 8 18 true 65427 :=
  at197p9l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at197p9l8m18r65423 : Cell 197 823 9 8 18 true 65423 :=
  at197p9l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at197p9l8m18r65426 : Cell 197 823 9 8 18 true 65426 :=
  (Cell.halves (i := 9) (l := 8) at197p18l9m18r65426 at197p19l9m18r65426)

private def at197p20l9batch0 : List Branch :=
  [⟨17, true, 65425, [], 0x0f8b⟩,
   ⟨17, true, 65427, [], 0x0e8b⟩,
   ⟨17, true, 65423, [], 0x0f89⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p20l9batch0Ok : proved 197 823 20 9 at197p20l9batch0 := by
  apply History.verify_sound (p := prefix20p9u197) prefix20p9u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at197p20l9m18r65425 : Cell 197 823 20 9 18 true 65425 :=
  at197p20l9batch0Ok.1

theorem at197p20l9m18r65427 : Cell 197 823 20 9 18 true 65427 :=
  at197p20l9batch0Ok.2.1

theorem at197p20l9m18r65423 : Cell 197 823 20 9 18 true 65423 :=
  at197p20l9batch0Ok.2.2.1

private def at197p21l9batch0 : List Branch :=
  [⟨17, true, 65425, [], 0x0d8e⟩,
   ⟨17, true, 65427, [], 0x0c8e⟩,
   ⟨17, true, 65423, [], 0x0c8e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p21l9batch0Ok : proved 197 823 21 9 at197p21l9batch0 := by
  apply History.verify_sound (p := prefix21p9u197) prefix21p9u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at197p21l9m18r65425 : Cell 197 823 21 9 18 true 65425 :=
  at197p21l9batch0Ok.1

theorem at197p21l9m18r65427 : Cell 197 823 21 9 18 true 65427 :=
  at197p21l9batch0Ok.2.1

theorem at197p21l9m18r65423 : Cell 197 823 21 9 18 true 65423 :=
  at197p21l9batch0Ok.2.2.1

private def at197p10l8batch0 : List Branch :=
  [⟨17, false, 65426, [], 0x0d8d⟩,
   ⟨17, true, 65428, [], 0x0d8d⟩,
   ⟨17, true, 65426, [], 0x0e8d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p10l8batch0Ok : proved 197 823 10 8 at197p10l8batch0 := by
  apply History.verify_sound (p := prefix10p8u197) prefix10p8u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at197p10l8a18r65426 : Cell 197 823 10 8 18 false 65426 :=
  at197p10l8batch0Ok.1

theorem at197p10l8m18r65428 : Cell 197 823 10 8 18 true 65428 :=
  at197p10l8batch0Ok.2.1

theorem at197p10l8m18r65426 : Cell 197 823 10 8 18 true 65426 :=
  at197p10l8batch0Ok.2.2.1

theorem at197p10l8m18r65425 : Cell 197 823 10 8 18 true 65425 :=
  (Cell.halves (i := 10) (l := 8) at197p20l9m18r65425 at197p21l9m18r65425)

theorem at197p10l8m18r65427 : Cell 197 823 10 8 18 true 65427 :=
  (Cell.halves (i := 10) (l := 8) at197p20l9m18r65427 at197p21l9m18r65427)

theorem at197p10l8m18r65423 : Cell 197 823 10 8 18 true 65423 :=
  (Cell.halves (i := 10) (l := 8) at197p20l9m18r65423 at197p21l9m18r65423)

private def at197p11l8batch0 : List Branch :=
  [⟨17, false, 65426, [], 0x0d8c⟩,
   ⟨17, true, 65428, [], 0x0e8a⟩,
   ⟨17, true, 65426, [], 0x0e8d⟩,
   ⟨17, true, 65425, [], 0x0d8d⟩,
   ⟨17, true, 65427, [], 0x0d8d⟩,
   ⟨17, true, 65423, [], 0x0d8d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p11l8batch0Ok : proved 197 823 11 8 at197p11l8batch0 := by
  apply History.verify_sound (p := prefix11p8u197) prefix11p8u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at197p11l8a18r65426 : Cell 197 823 11 8 18 false 65426 :=
  at197p11l8batch0Ok.1

theorem at197p11l8m18r65428 : Cell 197 823 11 8 18 true 65428 :=
  at197p11l8batch0Ok.2.1

theorem at197p11l8m18r65426 : Cell 197 823 11 8 18 true 65426 :=
  at197p11l8batch0Ok.2.2.1

theorem at197p11l8m18r65425 : Cell 197 823 11 8 18 true 65425 :=
  at197p11l8batch0Ok.2.2.2.1

theorem at197p11l8m18r65427 : Cell 197 823 11 8 18 true 65427 :=
  at197p11l8batch0Ok.2.2.2.2.1

theorem at197p11l8m18r65423 : Cell 197 823 11 8 18 true 65423 :=
  at197p11l8batch0Ok.2.2.2.2.2.1

private def at197p5l7batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0e8c⟩,
   ⟨17, false, 65428, [], 0x0d8c⟩,
   ⟨17, false, 65430, [], 0x0c8c⟩,
   ⟨17, false, 65422, [], 0x0d8c⟩,
   ⟨17, false, 65425, [], 0x108c⟩,
   ⟨17, false, 65429, [], 0x0d8c⟩,
   ⟨17, false, 65421, [], 0x0d8b⟩,
   ⟨17, false, 65427, [], 0x0e8c⟩,
   ⟨17, false, 65423, [], 0x0e8c⟩,
   ⟨17, true, 65424, [], 0x0f8d⟩,
   ⟨17, true, 65430, [], 0x0e8a⟩,
   ⟨17, true, 65422, [], 0x0d8d⟩,
   ⟨17, true, 65429, [], 0x0f8b⟩,
   ⟨17, true, 65421, [], 0x0d8c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p5l7batch0Ok : proved 197 823 5 7 at197p5l7batch0 := by
  apply History.verify_sound (p := prefix5p7u197) prefix5p7u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at197p5l7a18r65424 : Cell 197 823 5 7 18 false 65424 :=
  at197p5l7batch0Ok.1

theorem at197p5l7a18r65428 : Cell 197 823 5 7 18 false 65428 :=
  at197p5l7batch0Ok.2.1

theorem at197p5l7a18r65430 : Cell 197 823 5 7 18 false 65430 :=
  at197p5l7batch0Ok.2.2.1

theorem at197p5l7a18r65422 : Cell 197 823 5 7 18 false 65422 :=
  at197p5l7batch0Ok.2.2.2.1

theorem at197p5l7a18r65425 : Cell 197 823 5 7 18 false 65425 :=
  at197p5l7batch0Ok.2.2.2.2.1

theorem at197p5l7a18r65429 : Cell 197 823 5 7 18 false 65429 :=
  at197p5l7batch0Ok.2.2.2.2.2.1

theorem at197p5l7a18r65421 : Cell 197 823 5 7 18 false 65421 :=
  at197p5l7batch0Ok.2.2.2.2.2.2.1

theorem at197p5l7a18r65427 : Cell 197 823 5 7 18 false 65427 :=
  at197p5l7batch0Ok.2.2.2.2.2.2.2.1

theorem at197p5l7a18r65423 : Cell 197 823 5 7 18 false 65423 :=
  at197p5l7batch0Ok.2.2.2.2.2.2.2.2.1

theorem at197p5l7m18r65424 : Cell 197 823 5 7 18 true 65424 :=
  at197p5l7batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at197p5l7m18r65430 : Cell 197 823 5 7 18 true 65430 :=
  at197p5l7batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at197p5l7m18r65422 : Cell 197 823 5 7 18 true 65422 :=
  at197p5l7batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at197p5l7m18r65429 : Cell 197 823 5 7 18 true 65429 :=
  at197p5l7batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at197p5l7m18r65421 : Cell 197 823 5 7 18 true 65421 :=
  at197p5l7batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at197p5l7a18r65426 : Cell 197 823 5 7 18 false 65426 :=
  (Cell.halves (i := 5) (l := 7) at197p10l8a18r65426 at197p11l8a18r65426)

theorem at197p5l7m18r65428 : Cell 197 823 5 7 18 true 65428 :=
  (Cell.halves (i := 5) (l := 7) at197p10l8m18r65428 at197p11l8m18r65428)

theorem at197p5l7m18r65426 : Cell 197 823 5 7 18 true 65426 :=
  (Cell.halves (i := 5) (l := 7) at197p10l8m18r65426 at197p11l8m18r65426)

theorem at197p5l7m18r65425 : Cell 197 823 5 7 18 true 65425 :=
  (Cell.halves (i := 5) (l := 7) at197p10l8m18r65425 at197p11l8m18r65425)

theorem at197p5l7m18r65427 : Cell 197 823 5 7 18 true 65427 :=
  (Cell.halves (i := 5) (l := 7) at197p10l8m18r65427 at197p11l8m18r65427)

theorem at197p5l7m18r65423 : Cell 197 823 5 7 18 true 65423 :=
  (Cell.halves (i := 5) (l := 7) at197p10l8m18r65423 at197p11l8m18r65423)

end CollatzLocal.Narrow.TwinClaim
end
