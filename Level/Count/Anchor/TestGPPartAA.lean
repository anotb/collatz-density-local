module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixDN
public import Level.Count.Angles.PrefixDO
public import Level.Count.Angles.PrefixAT
public import Level.Count.Angles.PrefixAV
public import Level.Count.Angles.PrefixS
public import Level.Count.Angles.PrefixX

/-! # The unmarked estimate at binary skip 197 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at197p24l9batch0 : List Branch :=
  [⟨17, true, 65426, [], 0x0e8a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p24l9batch0Ok : proved 197 823 24 9 at197p24l9batch0 := by
  apply History.verify_sound (p := prefix24p9u197) prefix24p9u197Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at197p24l9m18r65426 : Cell 197 823 24 9 18 true 65426 :=
  at197p24l9batch0Ok.1

private def at197p25l9batch0 : List Branch :=
  [⟨17, true, 65426, [], 0x0c8d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p25l9batch0Ok : proved 197 823 25 9 at197p25l9batch0 := by
  apply History.verify_sound (p := prefix25p9u197) prefix25p9u197Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at197p25l9m18r65426 : Cell 197 823 25 9 18 true 65426 :=
  at197p25l9batch0Ok.1

private def at197p12l8batch0 : List Branch :=
  [⟨17, true, 65424, [], 0x0e8a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p12l8batch0Ok : proved 197 823 12 8 at197p12l8batch0 := by
  apply History.verify_sound (p := prefix12p8u197) prefix12p8u197Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at197p12l8m18r65424 : Cell 197 823 12 8 18 true 65424 :=
  at197p12l8batch0Ok.1

theorem at197p12l8m18r65426 : Cell 197 823 12 8 18 true 65426 :=
  (Cell.halves (i := 12) (l := 8) at197p24l9m18r65426 at197p25l9m18r65426)

private def at197p13l8batch0 : List Branch :=
  [⟨17, true, 65424, [], 0x0c8d⟩,
   ⟨17, true, 65426, [], 0x0d8d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p13l8batch0Ok : proved 197 823 13 8 at197p13l8batch0 := by
  apply History.verify_sound (p := prefix13p8u197) prefix13p8u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at197p13l8m18r65424 : Cell 197 823 13 8 18 true 65424 :=
  at197p13l8batch0Ok.1

theorem at197p13l8m18r65426 : Cell 197 823 13 8 18 true 65426 :=
  at197p13l8batch0Ok.2.1

private def at197p6l7batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0e8b⟩,
   ⟨17, false, 65428, [], 0x0d8b⟩,
   ⟨17, false, 65426, [], 0x0e8b⟩,
   ⟨17, false, 65422, [], 0x0c8c⟩,
   ⟨17, false, 65425, [], 0x0d8c⟩,
   ⟨17, false, 65427, [], 0x0d8c⟩,
   ⟨17, false, 65423, [], 0x0d8c⟩,
   ⟨17, true, 65428, [], 0x0d8d⟩,
   ⟨17, true, 65425, [], 0x0f8c⟩,
   ⟨17, true, 65429, [], 0x0d8c⟩,
   ⟨17, true, 65421, [], 0x0c8d⟩,
   ⟨17, true, 65427, [], 0x0f8c⟩,
   ⟨17, true, 65423, [], 0x0e8c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p6l7batch0Ok : proved 197 823 6 7 at197p6l7batch0 := by
  apply History.verify_sound (p := prefix6p7u197) prefix6p7u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at197p6l7a18r65424 : Cell 197 823 6 7 18 false 65424 :=
  at197p6l7batch0Ok.1

theorem at197p6l7a18r65428 : Cell 197 823 6 7 18 false 65428 :=
  at197p6l7batch0Ok.2.1

theorem at197p6l7a18r65426 : Cell 197 823 6 7 18 false 65426 :=
  at197p6l7batch0Ok.2.2.1

theorem at197p6l7a18r65422 : Cell 197 823 6 7 18 false 65422 :=
  at197p6l7batch0Ok.2.2.2.1

theorem at197p6l7a18r65425 : Cell 197 823 6 7 18 false 65425 :=
  at197p6l7batch0Ok.2.2.2.2.1

theorem at197p6l7a18r65427 : Cell 197 823 6 7 18 false 65427 :=
  at197p6l7batch0Ok.2.2.2.2.2.1

theorem at197p6l7a18r65423 : Cell 197 823 6 7 18 false 65423 :=
  at197p6l7batch0Ok.2.2.2.2.2.2.1

theorem at197p6l7m18r65428 : Cell 197 823 6 7 18 true 65428 :=
  at197p6l7batch0Ok.2.2.2.2.2.2.2.1

theorem at197p6l7m18r65425 : Cell 197 823 6 7 18 true 65425 :=
  at197p6l7batch0Ok.2.2.2.2.2.2.2.2.1

theorem at197p6l7m18r65429 : Cell 197 823 6 7 18 true 65429 :=
  at197p6l7batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at197p6l7m18r65421 : Cell 197 823 6 7 18 true 65421 :=
  at197p6l7batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at197p6l7m18r65427 : Cell 197 823 6 7 18 true 65427 :=
  at197p6l7batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at197p6l7m18r65423 : Cell 197 823 6 7 18 true 65423 :=
  at197p6l7batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at197p6l7m18r65424 : Cell 197 823 6 7 18 true 65424 :=
  (Cell.halves (i := 6) (l := 7) at197p12l8m18r65424 at197p13l8m18r65424)

theorem at197p6l7m18r65426 : Cell 197 823 6 7 18 true 65426 :=
  (Cell.halves (i := 6) (l := 7) at197p12l8m18r65426 at197p13l8m18r65426)

private def at197p7l7batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0c8c⟩,
   ⟨17, false, 65428, [], 0x0c8d⟩,
   ⟨17, false, 65426, [], 0x0c8c⟩,
   ⟨17, false, 65422, [], 0x0d89⟩,
   ⟨17, false, 65425, [], 0x0d8b⟩,
   ⟨17, false, 65427, [], 0x0d8b⟩,
   ⟨17, false, 65423, [], 0x0c8b⟩,
   ⟨17, true, 65424, [], 0x0d8c⟩,
   ⟨17, true, 65428, [], 0x0d8c⟩,
   ⟨17, true, 65426, [], 0x0e8c⟩,
   ⟨17, true, 65425, [], 0x0e8c⟩,
   ⟨17, true, 65429, [], 0x0c8c⟩,
   ⟨17, true, 65421, [], 0x0e87⟩,
   ⟨17, true, 65427, [], 0x0e8c⟩,
   ⟨17, true, 65423, [], 0x0d8c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p7l7batch0Ok : proved 197 823 7 7 at197p7l7batch0 := by
  apply History.verify_sound (p := prefix7p7u197) prefix7p7u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at197p7l7a18r65424 : Cell 197 823 7 7 18 false 65424 :=
  at197p7l7batch0Ok.1

theorem at197p7l7a18r65428 : Cell 197 823 7 7 18 false 65428 :=
  at197p7l7batch0Ok.2.1

theorem at197p7l7a18r65426 : Cell 197 823 7 7 18 false 65426 :=
  at197p7l7batch0Ok.2.2.1

theorem at197p7l7a18r65422 : Cell 197 823 7 7 18 false 65422 :=
  at197p7l7batch0Ok.2.2.2.1

theorem at197p7l7a18r65425 : Cell 197 823 7 7 18 false 65425 :=
  at197p7l7batch0Ok.2.2.2.2.1

theorem at197p7l7a18r65427 : Cell 197 823 7 7 18 false 65427 :=
  at197p7l7batch0Ok.2.2.2.2.2.1

theorem at197p7l7a18r65423 : Cell 197 823 7 7 18 false 65423 :=
  at197p7l7batch0Ok.2.2.2.2.2.2.1

theorem at197p7l7m18r65424 : Cell 197 823 7 7 18 true 65424 :=
  at197p7l7batch0Ok.2.2.2.2.2.2.2.1

theorem at197p7l7m18r65428 : Cell 197 823 7 7 18 true 65428 :=
  at197p7l7batch0Ok.2.2.2.2.2.2.2.2.1

theorem at197p7l7m18r65426 : Cell 197 823 7 7 18 true 65426 :=
  at197p7l7batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at197p7l7m18r65425 : Cell 197 823 7 7 18 true 65425 :=
  at197p7l7batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at197p7l7m18r65429 : Cell 197 823 7 7 18 true 65429 :=
  at197p7l7batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at197p7l7m18r65421 : Cell 197 823 7 7 18 true 65421 :=
  at197p7l7batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at197p7l7m18r65427 : Cell 197 823 7 7 18 true 65427 :=
  at197p7l7batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at197p7l7m18r65423 : Cell 197 823 7 7 18 true 65423 :=
  at197p7l7batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
