module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAU
public import Level.Count.Angles.PrefixBZ
public import Level.Count.Angles.PrefixCA
public import Level.Count.Angles.PrefixAW
public import Level.Count.Angles.PrefixT
public import Level.Count.Angles.PrefixAY
public import Level.Count.Angles.PrefixAZ
public import Level.Count.Angles.PrefixY

/-! # The unmarked estimate at binary skip 189 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at189p12l9batch0 : List Branch :=
  [⟨17, false, 65430, [], 0x0e87⟩,
   ⟨17, false, 65429, [], 0x0d88⟩,
   ⟨17, false, 65431, [], 0x0d88⟩,
   ⟨17, true, 65430, [], 0x0e89⟩,
   ⟨17, true, 65429, [], 0x0e88⟩,
   ⟨17, true, 65431, [], 0x0e88⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p12l9batch0Ok : proved 189 823 12 9 at189p12l9batch0 := by
  apply History.verify_sound (p := prefix12p9u189) prefix12p9u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at189p12l9a18r65430 : Cell 189 823 12 9 18 false 65430 :=
  at189p12l9batch0Ok.1

theorem at189p12l9a18r65429 : Cell 189 823 12 9 18 false 65429 :=
  at189p12l9batch0Ok.2.1

theorem at189p12l9a18r65431 : Cell 189 823 12 9 18 false 65431 :=
  at189p12l9batch0Ok.2.2.1

theorem at189p12l9m18r65430 : Cell 189 823 12 9 18 true 65430 :=
  at189p12l9batch0Ok.2.2.2.1

theorem at189p12l9m18r65429 : Cell 189 823 12 9 18 true 65429 :=
  at189p12l9batch0Ok.2.2.2.2.1

theorem at189p12l9m18r65431 : Cell 189 823 12 9 18 true 65431 :=
  at189p12l9batch0Ok.2.2.2.2.2.1

private def at189p26l10batch0 : List Branch :=
  [⟨17, false, 65429, [], 0x0c89⟩,
   ⟨17, false, 65431, [], 0x0c89⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p26l10batch0Ok : proved 189 823 26 10 at189p26l10batch0 := by
  apply History.verify_sound (p := prefix26p10u189) prefix26p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at189p26l10a18r65429 : Cell 189 823 26 10 18 false 65429 :=
  at189p26l10batch0Ok.1

theorem at189p26l10a18r65431 : Cell 189 823 26 10 18 false 65431 :=
  at189p26l10batch0Ok.2.1

private def at189p27l10batch0 : List Branch :=
  [⟨17, false, 65429, [], 0x0e85⟩,
   ⟨17, false, 65431, [], 0x0f84⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p27l10batch0Ok : proved 189 823 27 10 at189p27l10batch0 := by
  apply History.verify_sound (p := prefix27p10u189) prefix27p10u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at189p27l10a18r65429 : Cell 189 823 27 10 18 false 65429 :=
  at189p27l10batch0Ok.1

theorem at189p27l10a18r65431 : Cell 189 823 27 10 18 false 65431 :=
  at189p27l10batch0Ok.2.1

private def at189p13l9batch0 : List Branch :=
  [⟨17, false, 65430, [], 0x0c89⟩,
   ⟨17, true, 65430, [], 0x0e88⟩,
   ⟨17, true, 65429, [], 0x0e88⟩,
   ⟨17, true, 65431, [], 0x0e88⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p13l9batch0Ok : proved 189 823 13 9 at189p13l9batch0 := by
  apply History.verify_sound (p := prefix13p9u189) prefix13p9u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at189p13l9a18r65430 : Cell 189 823 13 9 18 false 65430 :=
  at189p13l9batch0Ok.1

theorem at189p13l9m18r65430 : Cell 189 823 13 9 18 true 65430 :=
  at189p13l9batch0Ok.2.1

theorem at189p13l9m18r65429 : Cell 189 823 13 9 18 true 65429 :=
  at189p13l9batch0Ok.2.2.1

theorem at189p13l9m18r65431 : Cell 189 823 13 9 18 true 65431 :=
  at189p13l9batch0Ok.2.2.2.1

theorem at189p13l9a18r65429 : Cell 189 823 13 9 18 false 65429 :=
  (Cell.halves (i := 13) (l := 9) at189p26l10a18r65429 at189p27l10a18r65429)

theorem at189p13l9a18r65431 : Cell 189 823 13 9 18 false 65431 :=
  (Cell.halves (i := 13) (l := 9) at189p26l10a18r65431 at189p27l10a18r65431)

private def at189p6l8batch0 : List Branch :=
  [⟨17, false, 65432, [], 0x0d87⟩,
   ⟨17, false, 65428, [], 0x0e87⟩,
   ⟨17, false, 65433, [], 0x0c88⟩,
   ⟨17, false, 65427, [], 0x0e87⟩,
   ⟨17, true, 65432, [], 0x0e88⟩,
   ⟨17, true, 65428, [], 0x0f88⟩,
   ⟨17, true, 65426, [], 0x0d88⟩,
   ⟨17, true, 65433, [], 0x0d88⟩,
   ⟨17, true, 65427, [], 0x0e88⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p6l8batch0Ok : proved 189 823 6 8 at189p6l8batch0 := by
  apply History.verify_sound (p := prefix6p8u189) prefix6p8u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at189p6l8a18r65432 : Cell 189 823 6 8 18 false 65432 :=
  at189p6l8batch0Ok.1

theorem at189p6l8a18r65428 : Cell 189 823 6 8 18 false 65428 :=
  at189p6l8batch0Ok.2.1

theorem at189p6l8a18r65433 : Cell 189 823 6 8 18 false 65433 :=
  at189p6l8batch0Ok.2.2.1

theorem at189p6l8a18r65427 : Cell 189 823 6 8 18 false 65427 :=
  at189p6l8batch0Ok.2.2.2.1

theorem at189p6l8m18r65432 : Cell 189 823 6 8 18 true 65432 :=
  at189p6l8batch0Ok.2.2.2.2.1

theorem at189p6l8m18r65428 : Cell 189 823 6 8 18 true 65428 :=
  at189p6l8batch0Ok.2.2.2.2.2.1

theorem at189p6l8m18r65426 : Cell 189 823 6 8 18 true 65426 :=
  at189p6l8batch0Ok.2.2.2.2.2.2.1

theorem at189p6l8m18r65433 : Cell 189 823 6 8 18 true 65433 :=
  at189p6l8batch0Ok.2.2.2.2.2.2.2.1

theorem at189p6l8m18r65427 : Cell 189 823 6 8 18 true 65427 :=
  at189p6l8batch0Ok.2.2.2.2.2.2.2.2.1

theorem at189p6l8a18r65430 : Cell 189 823 6 8 18 false 65430 :=
  (Cell.halves (i := 6) (l := 8) at189p12l9a18r65430 at189p13l9a18r65430)

theorem at189p6l8a18r65429 : Cell 189 823 6 8 18 false 65429 :=
  (Cell.halves (i := 6) (l := 8) at189p12l9a18r65429 at189p13l9a18r65429)

theorem at189p6l8a18r65431 : Cell 189 823 6 8 18 false 65431 :=
  (Cell.halves (i := 6) (l := 8) at189p12l9a18r65431 at189p13l9a18r65431)

theorem at189p6l8m18r65430 : Cell 189 823 6 8 18 true 65430 :=
  (Cell.halves (i := 6) (l := 8) at189p12l9m18r65430 at189p13l9m18r65430)

theorem at189p6l8m18r65429 : Cell 189 823 6 8 18 true 65429 :=
  (Cell.halves (i := 6) (l := 8) at189p12l9m18r65429 at189p13l9m18r65429)

theorem at189p6l8m18r65431 : Cell 189 823 6 8 18 true 65431 :=
  (Cell.halves (i := 6) (l := 8) at189p12l9m18r65431 at189p13l9m18r65431)

private def at189p14l9batch0 : List Branch :=
  [⟨17, true, 65430, [], 0x0e88⟩,
   ⟨17, true, 65429, [], 0x0e87⟩,
   ⟨17, true, 65431, [], 0x0e87⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p14l9batch0Ok : proved 189 823 14 9 at189p14l9batch0 := by
  apply History.verify_sound (p := prefix14p9u189) prefix14p9u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at189p14l9m18r65430 : Cell 189 823 14 9 18 true 65430 :=
  at189p14l9batch0Ok.1

theorem at189p14l9m18r65429 : Cell 189 823 14 9 18 true 65429 :=
  at189p14l9batch0Ok.2.1

theorem at189p14l9m18r65431 : Cell 189 823 14 9 18 true 65431 :=
  at189p14l9batch0Ok.2.2.1

private def at189p15l9batch0 : List Branch :=
  [⟨17, true, 65430, [], 0x0e87⟩,
   ⟨17, true, 65429, [], 0x0d89⟩,
   ⟨17, true, 65431, [], 0x0d89⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p15l9batch0Ok : proved 189 823 15 9 at189p15l9batch0 := by
  apply History.verify_sound (p := prefix15p9u189) prefix15p9u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at189p15l9m18r65430 : Cell 189 823 15 9 18 true 65430 :=
  at189p15l9batch0Ok.1

theorem at189p15l9m18r65429 : Cell 189 823 15 9 18 true 65429 :=
  at189p15l9batch0Ok.2.1

theorem at189p15l9m18r65431 : Cell 189 823 15 9 18 true 65431 :=
  at189p15l9batch0Ok.2.2.1

private def at189p7l8batch0 : List Branch :=
  [⟨17, false, 65432, [], 0x0c88⟩,
   ⟨17, false, 65428, [], 0x0d88⟩,
   ⟨17, false, 65430, [], 0x0d88⟩,
   ⟨17, false, 65433, [], 0x0d84⟩,
   ⟨17, false, 65429, [], 0x0d88⟩,
   ⟨17, false, 65427, [], 0x0d88⟩,
   ⟨17, false, 65431, [], 0x0d88⟩,
   ⟨17, true, 65432, [], 0x0e87⟩,
   ⟨17, true, 65428, [], 0x0f87⟩,
   ⟨17, true, 65426, [], 0x0e86⟩,
   ⟨17, true, 65433, [], 0x0d87⟩,
   ⟨17, true, 65427, [], 0x0e87⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p7l8batch0Ok : proved 189 823 7 8 at189p7l8batch0 := by
  apply History.verify_sound (p := prefix7p8u189) prefix7p8u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at189p7l8a18r65432 : Cell 189 823 7 8 18 false 65432 :=
  at189p7l8batch0Ok.1

theorem at189p7l8a18r65428 : Cell 189 823 7 8 18 false 65428 :=
  at189p7l8batch0Ok.2.1

theorem at189p7l8a18r65430 : Cell 189 823 7 8 18 false 65430 :=
  at189p7l8batch0Ok.2.2.1

theorem at189p7l8a18r65433 : Cell 189 823 7 8 18 false 65433 :=
  at189p7l8batch0Ok.2.2.2.1

theorem at189p7l8a18r65429 : Cell 189 823 7 8 18 false 65429 :=
  at189p7l8batch0Ok.2.2.2.2.1

theorem at189p7l8a18r65427 : Cell 189 823 7 8 18 false 65427 :=
  at189p7l8batch0Ok.2.2.2.2.2.1

theorem at189p7l8a18r65431 : Cell 189 823 7 8 18 false 65431 :=
  at189p7l8batch0Ok.2.2.2.2.2.2.1

theorem at189p7l8m18r65432 : Cell 189 823 7 8 18 true 65432 :=
  at189p7l8batch0Ok.2.2.2.2.2.2.2.1

theorem at189p7l8m18r65428 : Cell 189 823 7 8 18 true 65428 :=
  at189p7l8batch0Ok.2.2.2.2.2.2.2.2.1

theorem at189p7l8m18r65426 : Cell 189 823 7 8 18 true 65426 :=
  at189p7l8batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at189p7l8m18r65433 : Cell 189 823 7 8 18 true 65433 :=
  at189p7l8batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at189p7l8m18r65427 : Cell 189 823 7 8 18 true 65427 :=
  at189p7l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at189p7l8m18r65430 : Cell 189 823 7 8 18 true 65430 :=
  (Cell.halves (i := 7) (l := 8) at189p14l9m18r65430 at189p15l9m18r65430)

theorem at189p7l8m18r65429 : Cell 189 823 7 8 18 true 65429 :=
  (Cell.halves (i := 7) (l := 8) at189p14l9m18r65429 at189p15l9m18r65429)

theorem at189p7l8m18r65431 : Cell 189 823 7 8 18 true 65431 :=
  (Cell.halves (i := 7) (l := 8) at189p14l9m18r65431 at189p15l9m18r65431)

end CollatzLocal.Narrow.TwinClaim
end
