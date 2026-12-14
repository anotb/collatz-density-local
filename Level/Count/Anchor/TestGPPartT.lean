module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBR
public import Level.Count.Angles.PrefixBT
public import Level.Count.Angles.PrefixCH
public import Level.Count.Angles.PrefixCI
public import Level.Count.Angles.PrefixAN

/-! # The unmarked estimate at binary skip 197 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at197p18l10batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0e8e⟩,
   ⟨17, false, 65428, [], 0x0d8d⟩,
   ⟨17, false, 65426, [], 0x0e8e⟩,
   ⟨17, false, 65422, [], 0x0d8e⟩,
   ⟨17, false, 65425, [], 0x0e8f13850000⟩,
   ⟨17, false, 65429, [], 0x0c8e⟩,
   ⟨17, false, 65421, [], 0x0d8d⟩,
   ⟨17, false, 65427, [], 0x0d901485000013850000⟩,
   ⟨17, false, 65423, [], 0x108c⟩,
   ⟨17, true, 65424, [], 0x0f8f13850000⟩,
   ⟨17, true, 65428, [], 0x0e8e⟩,
   ⟨17, true, 65420, [], 0x0c8f13850000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p18l10batch0Ok : proved 197 823 18 10 at197p18l10batch0 := by
  apply History.verify_sound (p := prefix18p10u197) prefix18p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at197p18l10a18r65424 : Cell 197 823 18 10 18 false 65424 :=
  at197p18l10batch0Ok.1

theorem at197p18l10a18r65428 : Cell 197 823 18 10 18 false 65428 :=
  at197p18l10batch0Ok.2.1

theorem at197p18l10a18r65426 : Cell 197 823 18 10 18 false 65426 :=
  at197p18l10batch0Ok.2.2.1

theorem at197p18l10a18r65422 : Cell 197 823 18 10 18 false 65422 :=
  at197p18l10batch0Ok.2.2.2.1

theorem at197p18l10a18r65425 : Cell 197 823 18 10 18 false 65425 :=
  at197p18l10batch0Ok.2.2.2.2.1

theorem at197p18l10a18r65429 : Cell 197 823 18 10 18 false 65429 :=
  at197p18l10batch0Ok.2.2.2.2.2.1

theorem at197p18l10a18r65421 : Cell 197 823 18 10 18 false 65421 :=
  at197p18l10batch0Ok.2.2.2.2.2.2.1

theorem at197p18l10a18r65427 : Cell 197 823 18 10 18 false 65427 :=
  at197p18l10batch0Ok.2.2.2.2.2.2.2.1

theorem at197p18l10a18r65423 : Cell 197 823 18 10 18 false 65423 :=
  at197p18l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at197p18l10m18r65424 : Cell 197 823 18 10 18 true 65424 :=
  at197p18l10batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at197p18l10m18r65428 : Cell 197 823 18 10 18 true 65428 :=
  at197p18l10batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at197p18l10m18r65420 : Cell 197 823 18 10 18 true 65420 :=
  at197p18l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

private def at197p18l10batch1 : List Branch :=
  [⟨17, true, 65426, [], 0x0e90158500001485000013850000⟩,
   ⟨17, true, 65430, [], 0x0c8e⟩,
   ⟨17, true, 65422, [], 0x0e8e⟩,
   ⟨17, true, 65425, [], 0x0e90158500001485000013850000⟩,
   ⟨17, true, 65429, [], 0x0d8e⟩,
   ⟨17, true, 65421, [], 0x0d8e⟩,
   ⟨17, true, 65427, [], 0x0e8f13850000⟩,
   ⟨17, true, 65423, [], 0x0f8e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p18l10batch1Ok : proved 197 823 18 10 at197p18l10batch1 := by
  apply History.verify_sound (p := prefix18p10u197) prefix18p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at197p18l10m18r65426 : Cell 197 823 18 10 18 true 65426 :=
  at197p18l10batch1Ok.1

theorem at197p18l10m18r65430 : Cell 197 823 18 10 18 true 65430 :=
  at197p18l10batch1Ok.2.1

theorem at197p18l10m18r65422 : Cell 197 823 18 10 18 true 65422 :=
  at197p18l10batch1Ok.2.2.1

theorem at197p18l10m18r65425 : Cell 197 823 18 10 18 true 65425 :=
  at197p18l10batch1Ok.2.2.2.1

theorem at197p18l10m18r65429 : Cell 197 823 18 10 18 true 65429 :=
  at197p18l10batch1Ok.2.2.2.2.1

theorem at197p18l10m18r65421 : Cell 197 823 18 10 18 true 65421 :=
  at197p18l10batch1Ok.2.2.2.2.2.1

theorem at197p18l10m18r65427 : Cell 197 823 18 10 18 true 65427 :=
  at197p18l10batch1Ok.2.2.2.2.2.2.1

theorem at197p18l10m18r65423 : Cell 197 823 18 10 18 true 65423 :=
  at197p18l10batch1Ok.2.2.2.2.2.2.2.1

private def at197p19l10batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0e8e⟩,
   ⟨17, false, 65428, [], 0x0d8e⟩,
   ⟨17, false, 65426, [], 0x0e8e⟩,
   ⟨17, false, 65422, [], 0x0d8e⟩,
   ⟨17, false, 65425, [], 0x0e8e⟩,
   ⟨17, false, 65429, [], 0x0d8c⟩,
   ⟨17, false, 65421, [], 0x0d8e⟩,
   ⟨17, false, 65427, [], 0x0d8e⟩,
   ⟨17, false, 65423, [], 0x0e8e⟩,
   ⟨17, true, 65424, [], 0x0e8f1485000013850000⟩,
   ⟨17, true, 65428, [], 0x0e8d⟩,
   ⟨17, true, 65420, [], 0x0d8e⟩,
   ⟨17, true, 65426, [], 0x0f8f13850000⟩,
   ⟨17, true, 65430, [], 0x0c8e⟩,
   ⟨17, true, 65422, [], 0x0e8d⟩,
   ⟨17, true, 65425, [], 0x108f13850000⟩,
   ⟨17, true, 65429, [], 0x0d8e⟩,
   ⟨17, true, 65421, [], 0x0e8d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p19l10batch0Ok : proved 197 823 19 10 at197p19l10batch0 := by
  apply History.verify_sound (p := prefix19p10u197) prefix19p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at197p19l10a18r65424 : Cell 197 823 19 10 18 false 65424 :=
  at197p19l10batch0Ok.1

theorem at197p19l10a18r65428 : Cell 197 823 19 10 18 false 65428 :=
  at197p19l10batch0Ok.2.1

theorem at197p19l10a18r65426 : Cell 197 823 19 10 18 false 65426 :=
  at197p19l10batch0Ok.2.2.1

theorem at197p19l10a18r65422 : Cell 197 823 19 10 18 false 65422 :=
  at197p19l10batch0Ok.2.2.2.1

theorem at197p19l10a18r65425 : Cell 197 823 19 10 18 false 65425 :=
  at197p19l10batch0Ok.2.2.2.2.1

theorem at197p19l10a18r65429 : Cell 197 823 19 10 18 false 65429 :=
  at197p19l10batch0Ok.2.2.2.2.2.1

theorem at197p19l10a18r65421 : Cell 197 823 19 10 18 false 65421 :=
  at197p19l10batch0Ok.2.2.2.2.2.2.1

theorem at197p19l10a18r65427 : Cell 197 823 19 10 18 false 65427 :=
  at197p19l10batch0Ok.2.2.2.2.2.2.2.1

theorem at197p19l10a18r65423 : Cell 197 823 19 10 18 false 65423 :=
  at197p19l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at197p19l10m18r65424 : Cell 197 823 19 10 18 true 65424 :=
  at197p19l10batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at197p19l10m18r65428 : Cell 197 823 19 10 18 true 65428 :=
  at197p19l10batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at197p19l10m18r65420 : Cell 197 823 19 10 18 true 65420 :=
  at197p19l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at197p19l10m18r65426 : Cell 197 823 19 10 18 true 65426 :=
  at197p19l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at197p19l10m18r65430 : Cell 197 823 19 10 18 true 65430 :=
  at197p19l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at197p19l10m18r65422 : Cell 197 823 19 10 18 true 65422 :=
  at197p19l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at197p19l10m18r65425 : Cell 197 823 19 10 18 true 65425 :=
  at197p19l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at197p19l10m18r65429 : Cell 197 823 19 10 18 true 65429 :=
  at197p19l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at197p19l10m18r65421 : Cell 197 823 19 10 18 true 65421 :=
  at197p19l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private def at197p19l10batch1 : List Branch :=
  [⟨17, true, 65427, [], 0x118e⟩,
   ⟨17, true, 65423, [], 0x108d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p19l10batch1Ok : proved 197 823 19 10 at197p19l10batch1 := by
  apply History.verify_sound (p := prefix19p10u197) prefix19p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at197p19l10m18r65427 : Cell 197 823 19 10 18 true 65427 :=
  at197p19l10batch1Ok.1

theorem at197p19l10m18r65423 : Cell 197 823 19 10 18 true 65423 :=
  at197p19l10batch1Ok.2.1

private def at197p20l10batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0c9116850000158500001485000013850000⟩,
   ⟨17, false, 65426, [], 0x0d8f13850000⟩,
   ⟨17, false, 65425, [], 0x0e8e⟩,
   ⟨17, true, 65424, [], 0x118e⟩,
   ⟨17, true, 65426, [], 0x0e901485000013850000⟩,
   ⟨17, true, 65425, [], 0x0f8f1485000013850000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p20l10batch0Ok : proved 197 823 20 10 at197p20l10batch0 := by
  apply History.verify_sound (p := prefix20p10u197) prefix20p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at197p20l10a18r65424 : Cell 197 823 20 10 18 false 65424 :=
  at197p20l10batch0Ok.1

theorem at197p20l10a18r65426 : Cell 197 823 20 10 18 false 65426 :=
  at197p20l10batch0Ok.2.1

theorem at197p20l10a18r65425 : Cell 197 823 20 10 18 false 65425 :=
  at197p20l10batch0Ok.2.2.1

theorem at197p20l10m18r65424 : Cell 197 823 20 10 18 true 65424 :=
  at197p20l10batch0Ok.2.2.2.1

theorem at197p20l10m18r65426 : Cell 197 823 20 10 18 true 65426 :=
  at197p20l10batch0Ok.2.2.2.2.1

theorem at197p20l10m18r65425 : Cell 197 823 20 10 18 true 65425 :=
  at197p20l10batch0Ok.2.2.2.2.2.1

private def at197p20l10batch1 : List Branch :=
  [⟨17, true, 65427, [], 0x0f8e⟩,
   ⟨17, true, 65423, [], 0x0e8e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p20l10batch1Ok : proved 197 823 20 10 at197p20l10batch1 := by
  apply History.verify_sound (p := prefix20p10u197) prefix20p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at197p20l10m18r65427 : Cell 197 823 20 10 18 true 65427 :=
  at197p20l10batch1Ok.1

theorem at197p20l10m18r65423 : Cell 197 823 20 10 18 true 65423 :=
  at197p20l10batch1Ok.2.1

private def at197p21l10batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0e8e⟩,
   ⟨17, false, 65426, [], 0x0e8e⟩,
   ⟨17, false, 65425, [], 0x0f8d⟩,
   ⟨17, true, 65424, [], 0x0f8e⟩,
   ⟨17, true, 65426, [], 0x0e8f13850000⟩,
   ⟨17, true, 65425, [], 0x0e8f13850000⟩,
   ⟨17, true, 65427, [], 0x00921a85000019850000188500001785000016850000158500001485000013850000⟩,
   ⟨17, true, 65423, [], 0x0f8d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p21l10batch0Ok : proved 197 823 21 10 at197p21l10batch0 := by
  apply History.verify_sound (p := prefix21p10u197) prefix21p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at197p21l10a18r65424 : Cell 197 823 21 10 18 false 65424 :=
  at197p21l10batch0Ok.1

theorem at197p21l10a18r65426 : Cell 197 823 21 10 18 false 65426 :=
  at197p21l10batch0Ok.2.1

theorem at197p21l10a18r65425 : Cell 197 823 21 10 18 false 65425 :=
  at197p21l10batch0Ok.2.2.1

theorem at197p21l10m18r65424 : Cell 197 823 21 10 18 true 65424 :=
  at197p21l10batch0Ok.2.2.2.1

theorem at197p21l10m18r65426 : Cell 197 823 21 10 18 true 65426 :=
  at197p21l10batch0Ok.2.2.2.2.1

theorem at197p21l10m18r65425 : Cell 197 823 21 10 18 true 65425 :=
  at197p21l10batch0Ok.2.2.2.2.2.1

theorem at197p21l10m18r65427 : Cell 197 823 21 10 18 true 65427 :=
  at197p21l10batch0Ok.2.2.2.2.2.2.1

theorem at197p21l10m18r65423 : Cell 197 823 21 10 18 true 65423 :=
  at197p21l10batch0Ok.2.2.2.2.2.2.2.1

private def at197p10l9batch0 : List Branch :=
  [⟨17, false, 65428, [], 0x0e8c⟩,
   ⟨17, false, 65422, [], 0x0e8c⟩,
   ⟨17, false, 65429, [], 0x0c8e⟩,
   ⟨17, false, 65421, [], 0x0e8a⟩,
   ⟨17, false, 65427, [], 0x0e8d⟩,
   ⟨17, false, 65423, [], 0x0e8d⟩,
   ⟨17, true, 65428, [], 0x0e8e⟩,
   ⟨17, true, 65420, [], 0x0d8d⟩,
   ⟨17, true, 65430, [], 0x0d8d⟩,
   ⟨17, true, 65422, [], 0x0e8e⟩,
   ⟨17, true, 65429, [], 0x0e8d⟩,
   ⟨17, true, 65421, [], 0x0e8c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p10l9batch0Ok : proved 197 823 10 9 at197p10l9batch0 := by
  apply History.verify_sound (p := prefix10p9u197) prefix10p9u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at197p10l9a18r65428 : Cell 197 823 10 9 18 false 65428 :=
  at197p10l9batch0Ok.1

theorem at197p10l9a18r65422 : Cell 197 823 10 9 18 false 65422 :=
  at197p10l9batch0Ok.2.1

theorem at197p10l9a18r65429 : Cell 197 823 10 9 18 false 65429 :=
  at197p10l9batch0Ok.2.2.1

theorem at197p10l9a18r65421 : Cell 197 823 10 9 18 false 65421 :=
  at197p10l9batch0Ok.2.2.2.1

theorem at197p10l9a18r65427 : Cell 197 823 10 9 18 false 65427 :=
  at197p10l9batch0Ok.2.2.2.2.1

theorem at197p10l9a18r65423 : Cell 197 823 10 9 18 false 65423 :=
  at197p10l9batch0Ok.2.2.2.2.2.1

theorem at197p10l9m18r65428 : Cell 197 823 10 9 18 true 65428 :=
  at197p10l9batch0Ok.2.2.2.2.2.2.1

theorem at197p10l9m18r65420 : Cell 197 823 10 9 18 true 65420 :=
  at197p10l9batch0Ok.2.2.2.2.2.2.2.1

theorem at197p10l9m18r65430 : Cell 197 823 10 9 18 true 65430 :=
  at197p10l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at197p10l9m18r65422 : Cell 197 823 10 9 18 true 65422 :=
  at197p10l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at197p10l9m18r65429 : Cell 197 823 10 9 18 true 65429 :=
  at197p10l9batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at197p10l9m18r65421 : Cell 197 823 10 9 18 true 65421 :=
  at197p10l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at197p10l9a18r65424 : Cell 197 823 10 9 18 false 65424 :=
  (Cell.halves (i := 10) (l := 9) at197p20l10a18r65424 at197p21l10a18r65424)

theorem at197p10l9a18r65426 : Cell 197 823 10 9 18 false 65426 :=
  (Cell.halves (i := 10) (l := 9) at197p20l10a18r65426 at197p21l10a18r65426)

theorem at197p10l9a18r65425 : Cell 197 823 10 9 18 false 65425 :=
  (Cell.halves (i := 10) (l := 9) at197p20l10a18r65425 at197p21l10a18r65425)

theorem at197p10l9m18r65424 : Cell 197 823 10 9 18 true 65424 :=
  (Cell.halves (i := 10) (l := 9) at197p20l10m18r65424 at197p21l10m18r65424)

theorem at197p10l9m18r65426 : Cell 197 823 10 9 18 true 65426 :=
  (Cell.halves (i := 10) (l := 9) at197p20l10m18r65426 at197p21l10m18r65426)

theorem at197p10l9m18r65425 : Cell 197 823 10 9 18 true 65425 :=
  (Cell.halves (i := 10) (l := 9) at197p20l10m18r65425 at197p21l10m18r65425)

theorem at197p10l9m18r65427 : Cell 197 823 10 9 18 true 65427 :=
  (Cell.halves (i := 10) (l := 9) at197p20l10m18r65427 at197p21l10m18r65427)

theorem at197p10l9m18r65423 : Cell 197 823 10 9 18 true 65423 :=
  (Cell.halves (i := 10) (l := 9) at197p20l10m18r65423 at197p21l10m18r65423)

end CollatzLocal.Narrow.TwinClaim
end
