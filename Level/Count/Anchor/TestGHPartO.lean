module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBK
public import Level.Count.Angles.PrefixU
public import Level.Count.Anchor.TestGHPartN
public import Level.Count.Angles.PrefixBL
public import Level.Count.Angles.PrefixBN
public import Level.Count.Angles.PrefixZ

/-! # The unmarked estimate at binary skip 189 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at189p13l10batch0 : List Branch :=
  [⟨17, false, 65430, [], 0x0e89⟩,
   ⟨17, false, 65429, [], 0x0d8a1480000013800000⟩,
   ⟨17, true, 65428, [], 0x0f89⟩,
   ⟨17, true, 65430, [], 0x0e8a13800000⟩,
   ⟨17, true, 65429, [], 0x0e8b158000001480000013800000⟩,
   ⟨17, true, 65427, [], 0x0e8a13800000⟩,
   ⟨17, true, 65431, [], 0x0e8a13800000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p13l10batch0Ok : proved 189 823 13 10 at189p13l10batch0 := by
  apply History.verify_sound (p := prefix13p10u189) prefix13p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at189p13l10a18r65430 : Cell 189 823 13 10 18 false 65430 :=
  at189p13l10batch0Ok.1

theorem at189p13l10a18r65429 : Cell 189 823 13 10 18 false 65429 :=
  at189p13l10batch0Ok.2.1

theorem at189p13l10m18r65428 : Cell 189 823 13 10 18 true 65428 :=
  at189p13l10batch0Ok.2.2.1

theorem at189p13l10m18r65430 : Cell 189 823 13 10 18 true 65430 :=
  at189p13l10batch0Ok.2.2.2.1

theorem at189p13l10m18r65429 : Cell 189 823 13 10 18 true 65429 :=
  at189p13l10batch0Ok.2.2.2.2.1

theorem at189p13l10m18r65427 : Cell 189 823 13 10 18 true 65427 :=
  at189p13l10batch0Ok.2.2.2.2.2.1

theorem at189p13l10m18r65431 : Cell 189 823 13 10 18 true 65431 :=
  at189p13l10batch0Ok.2.2.2.2.2.2.1

private def at189p6l9batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0d88⟩,
   ⟨17, false, 65432, [], 0x0e88⟩,
   ⟨17, false, 65428, [], 0x0f89⟩,
   ⟨17, false, 65426, [], 0x0e89⟩,
   ⟨17, false, 65434, [], 0x0c88⟩,
   ⟨17, false, 65425, [], 0x0d88⟩,
   ⟨17, false, 65433, [], 0x0c89⟩,
   ⟨17, false, 65427, [], 0x0f88⟩,
   ⟨17, false, 65431, [], 0x0e89⟩,
   ⟨17, true, 65424, [], 0x0d89⟩,
   ⟨17, true, 65432, [], 0x1188⟩,
   ⟨17, true, 65426, [], 0x1087⟩,
   ⟨17, true, 65434, [], 0x0e86⟩,
   ⟨17, true, 65425, [], 0x0e88⟩,
   ⟨17, true, 65433, [], 0x0e87⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p6l9batch0Ok : proved 189 823 6 9 at189p6l9batch0 := by
  apply History.verify_sound (p := prefix6p9u189) prefix6p9u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at189p6l9a18r65424 : Cell 189 823 6 9 18 false 65424 :=
  at189p6l9batch0Ok.1

theorem at189p6l9a18r65432 : Cell 189 823 6 9 18 false 65432 :=
  at189p6l9batch0Ok.2.1

theorem at189p6l9a18r65428 : Cell 189 823 6 9 18 false 65428 :=
  at189p6l9batch0Ok.2.2.1

theorem at189p6l9a18r65426 : Cell 189 823 6 9 18 false 65426 :=
  at189p6l9batch0Ok.2.2.2.1

theorem at189p6l9a18r65434 : Cell 189 823 6 9 18 false 65434 :=
  at189p6l9batch0Ok.2.2.2.2.1

theorem at189p6l9a18r65425 : Cell 189 823 6 9 18 false 65425 :=
  at189p6l9batch0Ok.2.2.2.2.2.1

theorem at189p6l9a18r65433 : Cell 189 823 6 9 18 false 65433 :=
  at189p6l9batch0Ok.2.2.2.2.2.2.1

theorem at189p6l9a18r65427 : Cell 189 823 6 9 18 false 65427 :=
  at189p6l9batch0Ok.2.2.2.2.2.2.2.1

theorem at189p6l9a18r65431 : Cell 189 823 6 9 18 false 65431 :=
  at189p6l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at189p6l9m18r65424 : Cell 189 823 6 9 18 true 65424 :=
  at189p6l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at189p6l9m18r65432 : Cell 189 823 6 9 18 true 65432 :=
  at189p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at189p6l9m18r65426 : Cell 189 823 6 9 18 true 65426 :=
  at189p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at189p6l9m18r65434 : Cell 189 823 6 9 18 true 65434 :=
  at189p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at189p6l9m18r65425 : Cell 189 823 6 9 18 true 65425 :=
  at189p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at189p6l9m18r65433 : Cell 189 823 6 9 18 true 65433 :=
  at189p6l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at189p6l9a18r65430 : Cell 189 823 6 9 18 false 65430 :=
  (Cell.halves (i := 6) (l := 9) at189p12l10a18r65430 at189p13l10a18r65430)

theorem at189p6l9a18r65429 : Cell 189 823 6 9 18 false 65429 :=
  (Cell.halves (i := 6) (l := 9) at189p12l10a18r65429 at189p13l10a18r65429)

theorem at189p6l9m18r65428 : Cell 189 823 6 9 18 true 65428 :=
  (Cell.halves (i := 6) (l := 9) at189p12l10m18r65428 at189p13l10m18r65428)

theorem at189p6l9m18r65430 : Cell 189 823 6 9 18 true 65430 :=
  (Cell.halves (i := 6) (l := 9) at189p12l10m18r65430 at189p13l10m18r65430)

theorem at189p6l9m18r65429 : Cell 189 823 6 9 18 true 65429 :=
  (Cell.halves (i := 6) (l := 9) at189p12l10m18r65429 at189p13l10m18r65429)

theorem at189p6l9m18r65427 : Cell 189 823 6 9 18 true 65427 :=
  (Cell.halves (i := 6) (l := 9) at189p12l10m18r65427 at189p13l10m18r65427)

theorem at189p6l9m18r65431 : Cell 189 823 6 9 18 true 65431 :=
  (Cell.halves (i := 6) (l := 9) at189p12l10m18r65431 at189p13l10m18r65431)

private def at189p14l10batch0 : List Branch :=
  [⟨17, false, 65428, [], 0x0e88⟩,
   ⟨17, false, 65430, [], 0x0f88⟩,
   ⟨17, true, 65432, [], 0x0e89⟩,
   ⟨17, true, 65428, [], 0x0f89⟩,
   ⟨17, true, 65430, [], 0x0d8c16800000158000001480000013800000⟩,
   ⟨17, true, 65429, [], 0x0e8a13800000⟩,
   ⟨17, true, 65431, [], 0x0e89⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p14l10batch0Ok : proved 189 823 14 10 at189p14l10batch0 := by
  apply History.verify_sound (p := prefix14p10u189) prefix14p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at189p14l10a18r65428 : Cell 189 823 14 10 18 false 65428 :=
  at189p14l10batch0Ok.1

theorem at189p14l10a18r65430 : Cell 189 823 14 10 18 false 65430 :=
  at189p14l10batch0Ok.2.1

theorem at189p14l10m18r65432 : Cell 189 823 14 10 18 true 65432 :=
  at189p14l10batch0Ok.2.2.1

theorem at189p14l10m18r65428 : Cell 189 823 14 10 18 true 65428 :=
  at189p14l10batch0Ok.2.2.2.1

theorem at189p14l10m18r65430 : Cell 189 823 14 10 18 true 65430 :=
  at189p14l10batch0Ok.2.2.2.2.1

theorem at189p14l10m18r65429 : Cell 189 823 14 10 18 true 65429 :=
  at189p14l10batch0Ok.2.2.2.2.2.1

theorem at189p14l10m18r65431 : Cell 189 823 14 10 18 true 65431 :=
  at189p14l10batch0Ok.2.2.2.2.2.2.1

private def at189p15l10batch0 : List Branch :=
  [⟨17, false, 65428, [], 0x0e89⟩,
   ⟨17, false, 65430, [], 0x0d89⟩,
   ⟨17, true, 65432, [], 0x0d8a1480000013800000⟩,
   ⟨17, true, 65428, [], 0x0c8e19800000188000001780000016800000158000001480000013800000⟩,
   ⟨17, true, 65430, [], 0x0e8a13800000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p15l10batch0Ok : proved 189 823 15 10 at189p15l10batch0 := by
  apply History.verify_sound (p := prefix15p10u189) prefix15p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at189p15l10a18r65428 : Cell 189 823 15 10 18 false 65428 :=
  at189p15l10batch0Ok.1

theorem at189p15l10a18r65430 : Cell 189 823 15 10 18 false 65430 :=
  at189p15l10batch0Ok.2.1

theorem at189p15l10m18r65432 : Cell 189 823 15 10 18 true 65432 :=
  at189p15l10batch0Ok.2.2.1

theorem at189p15l10m18r65428 : Cell 189 823 15 10 18 true 65428 :=
  at189p15l10batch0Ok.2.2.2.1

theorem at189p15l10m18r65430 : Cell 189 823 15 10 18 true 65430 :=
  at189p15l10batch0Ok.2.2.2.2.1

private def at189p15l10batch1 : List Branch :=
  [⟨17, true, 65429, [], 0x118913800000⟩,
   ⟨17, true, 65431, [], 0x0e8a1480000013800000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p15l10batch1Ok : proved 189 823 15 10 at189p15l10batch1 := by
  apply History.verify_sound (p := prefix15p10u189) prefix15p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at189p15l10m18r65429 : Cell 189 823 15 10 18 true 65429 :=
  at189p15l10batch1Ok.1

theorem at189p15l10m18r65431 : Cell 189 823 15 10 18 true 65431 :=
  at189p15l10batch1Ok.2.1

private def at189p7l9batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0c88⟩,
   ⟨17, false, 65432, [], 0x0d88⟩,
   ⟨17, false, 65426, [], 0x0e88⟩,
   ⟨17, false, 65434, [], 0x0c89⟩,
   ⟨17, false, 65425, [], 0x0d87⟩,
   ⟨17, false, 65433, [], 0x0d88⟩,
   ⟨17, false, 65429, [], 0x0f89⟩,
   ⟨17, false, 65427, [], 0x0e89⟩,
   ⟨17, false, 65431, [], 0x0e88⟩,
   ⟨17, true, 65424, [], 0x0d87⟩,
   ⟨17, true, 65426, [], 0x0e88⟩,
   ⟨17, true, 65434, [], 0x0c89⟩,
   ⟨17, true, 65425, [], 0x0d88⟩,
   ⟨17, true, 65433, [], 0x0e88⟩,
   ⟨17, true, 65427, [], 0x1088⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p7l9batch0Ok : proved 189 823 7 9 at189p7l9batch0 := by
  apply History.verify_sound (p := prefix7p9u189) prefix7p9u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at189p7l9a18r65424 : Cell 189 823 7 9 18 false 65424 :=
  at189p7l9batch0Ok.1

theorem at189p7l9a18r65432 : Cell 189 823 7 9 18 false 65432 :=
  at189p7l9batch0Ok.2.1

theorem at189p7l9a18r65426 : Cell 189 823 7 9 18 false 65426 :=
  at189p7l9batch0Ok.2.2.1

theorem at189p7l9a18r65434 : Cell 189 823 7 9 18 false 65434 :=
  at189p7l9batch0Ok.2.2.2.1

theorem at189p7l9a18r65425 : Cell 189 823 7 9 18 false 65425 :=
  at189p7l9batch0Ok.2.2.2.2.1

theorem at189p7l9a18r65433 : Cell 189 823 7 9 18 false 65433 :=
  at189p7l9batch0Ok.2.2.2.2.2.1

theorem at189p7l9a18r65429 : Cell 189 823 7 9 18 false 65429 :=
  at189p7l9batch0Ok.2.2.2.2.2.2.1

theorem at189p7l9a18r65427 : Cell 189 823 7 9 18 false 65427 :=
  at189p7l9batch0Ok.2.2.2.2.2.2.2.1

theorem at189p7l9a18r65431 : Cell 189 823 7 9 18 false 65431 :=
  at189p7l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at189p7l9m18r65424 : Cell 189 823 7 9 18 true 65424 :=
  at189p7l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at189p7l9m18r65426 : Cell 189 823 7 9 18 true 65426 :=
  at189p7l9batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at189p7l9m18r65434 : Cell 189 823 7 9 18 true 65434 :=
  at189p7l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at189p7l9m18r65425 : Cell 189 823 7 9 18 true 65425 :=
  at189p7l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at189p7l9m18r65433 : Cell 189 823 7 9 18 true 65433 :=
  at189p7l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at189p7l9m18r65427 : Cell 189 823 7 9 18 true 65427 :=
  at189p7l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at189p7l9a18r65428 : Cell 189 823 7 9 18 false 65428 :=
  (Cell.halves (i := 7) (l := 9) at189p14l10a18r65428 at189p15l10a18r65428)

theorem at189p7l9a18r65430 : Cell 189 823 7 9 18 false 65430 :=
  (Cell.halves (i := 7) (l := 9) at189p14l10a18r65430 at189p15l10a18r65430)

theorem at189p7l9m18r65432 : Cell 189 823 7 9 18 true 65432 :=
  (Cell.halves (i := 7) (l := 9) at189p14l10m18r65432 at189p15l10m18r65432)

theorem at189p7l9m18r65428 : Cell 189 823 7 9 18 true 65428 :=
  (Cell.halves (i := 7) (l := 9) at189p14l10m18r65428 at189p15l10m18r65428)

theorem at189p7l9m18r65430 : Cell 189 823 7 9 18 true 65430 :=
  (Cell.halves (i := 7) (l := 9) at189p14l10m18r65430 at189p15l10m18r65430)

theorem at189p7l9m18r65429 : Cell 189 823 7 9 18 true 65429 :=
  (Cell.halves (i := 7) (l := 9) at189p14l10m18r65429 at189p15l10m18r65429)

theorem at189p7l9m18r65431 : Cell 189 823 7 9 18 true 65431 :=
  (Cell.halves (i := 7) (l := 9) at189p14l10m18r65431 at189p15l10m18r65431)

end CollatzLocal.Narrow.TwinClaim
end
