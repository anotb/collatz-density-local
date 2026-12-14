module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBK
public import Level.Count.Angles.PrefixBL

/-! # The unmarked estimate at binary skip 197 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at197p13l10batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0f8f13850000⟩,
   ⟨17, false, 65428, [], 0x0d8e⟩,
   ⟨17, false, 65420, [], 0x0d8e⟩,
   ⟨17, false, 65426, [], 0x118f1485000013850000⟩,
   ⟨17, false, 65430, [], 0x1185⟩,
   ⟨17, false, 65422, [], 0x0e8e⟩,
   ⟨17, false, 65425, [], 0x0e901485000013850000⟩,
   ⟨17, false, 65429, [], 0x0d8e⟩,
   ⟨17, false, 65421, [], 0x0e8e⟩,
   ⟨17, false, 65427, [], 0x0f8e⟩,
   ⟨17, false, 65419, [], 0x0d8d⟩,
   ⟨17, false, 65423, [], 0x0f8e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p13l10batch0Ok : proved 197 823 13 10 at197p13l10batch0 := by
  apply History.verify_sound (p := prefix13p10u197) prefix13p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at197p13l10a18r65424 : Cell 197 823 13 10 18 false 65424 :=
  at197p13l10batch0Ok.1

theorem at197p13l10a18r65428 : Cell 197 823 13 10 18 false 65428 :=
  at197p13l10batch0Ok.2.1

theorem at197p13l10a18r65420 : Cell 197 823 13 10 18 false 65420 :=
  at197p13l10batch0Ok.2.2.1

theorem at197p13l10a18r65426 : Cell 197 823 13 10 18 false 65426 :=
  at197p13l10batch0Ok.2.2.2.1

theorem at197p13l10a18r65430 : Cell 197 823 13 10 18 false 65430 :=
  at197p13l10batch0Ok.2.2.2.2.1

theorem at197p13l10a18r65422 : Cell 197 823 13 10 18 false 65422 :=
  at197p13l10batch0Ok.2.2.2.2.2.1

theorem at197p13l10a18r65425 : Cell 197 823 13 10 18 false 65425 :=
  at197p13l10batch0Ok.2.2.2.2.2.2.1

theorem at197p13l10a18r65429 : Cell 197 823 13 10 18 false 65429 :=
  at197p13l10batch0Ok.2.2.2.2.2.2.2.1

theorem at197p13l10a18r65421 : Cell 197 823 13 10 18 false 65421 :=
  at197p13l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at197p13l10a18r65427 : Cell 197 823 13 10 18 false 65427 :=
  at197p13l10batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at197p13l10a18r65419 : Cell 197 823 13 10 18 false 65419 :=
  at197p13l10batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at197p13l10a18r65423 : Cell 197 823 13 10 18 false 65423 :=
  at197p13l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

private def at197p13l10batch1 : List Branch :=
  [⟨17, true, 65424, [], 0x0e9116850000158500001485000013850000⟩,
   ⟨17, true, 65428, [], 0x0e901485000013850000⟩,
   ⟨17, true, 65420, [], 0x0e8d⟩,
   ⟨17, true, 65426, [], 0x0e9116850000158500001485000013850000⟩,
   ⟨17, true, 65430, [], 0x0d8e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p13l10batch1Ok : proved 197 823 13 10 at197p13l10batch1 := by
  apply History.verify_sound (p := prefix13p10u197) prefix13p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at197p13l10m18r65424 : Cell 197 823 13 10 18 true 65424 :=
  at197p13l10batch1Ok.1

theorem at197p13l10m18r65428 : Cell 197 823 13 10 18 true 65428 :=
  at197p13l10batch1Ok.2.1

theorem at197p13l10m18r65420 : Cell 197 823 13 10 18 true 65420 :=
  at197p13l10batch1Ok.2.2.1

theorem at197p13l10m18r65426 : Cell 197 823 13 10 18 true 65426 :=
  at197p13l10batch1Ok.2.2.2.1

theorem at197p13l10m18r65430 : Cell 197 823 13 10 18 true 65430 :=
  at197p13l10batch1Ok.2.2.2.2.1

private def at197p13l10batch2 : List Branch :=
  [⟨17, true, 65422, [], 0x0f8e13850000⟩,
   ⟨17, true, 65425, [], 0x0f9116850000158500001485000013850000⟩,
   ⟨17, true, 65429, [], 0x0e8e⟩,
   ⟨17, true, 65421, [], 0x0f8c⟩,
   ⟨17, true, 65427, [], 0x0e901485000013850000⟩,
   ⟨17, true, 65419, [], 0x0d8e⟩,
   ⟨17, true, 65423, [], 0x108f13850000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p13l10batch2Ok : proved 197 823 13 10 at197p13l10batch2 := by
  apply History.verify_sound (p := prefix13p10u197) prefix13p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at197p13l10m18r65422 : Cell 197 823 13 10 18 true 65422 :=
  at197p13l10batch2Ok.1

theorem at197p13l10m18r65425 : Cell 197 823 13 10 18 true 65425 :=
  at197p13l10batch2Ok.2.1

theorem at197p13l10m18r65429 : Cell 197 823 13 10 18 true 65429 :=
  at197p13l10batch2Ok.2.2.1

theorem at197p13l10m18r65421 : Cell 197 823 13 10 18 true 65421 :=
  at197p13l10batch2Ok.2.2.2.1

theorem at197p13l10m18r65427 : Cell 197 823 13 10 18 true 65427 :=
  at197p13l10batch2Ok.2.2.2.2.1

theorem at197p13l10m18r65419 : Cell 197 823 13 10 18 true 65419 :=
  at197p13l10batch2Ok.2.2.2.2.2.1

theorem at197p13l10m18r65423 : Cell 197 823 13 10 18 true 65423 :=
  at197p13l10batch2Ok.2.2.2.2.2.2.1

private def at197p14l10batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0f8f1485000013850000⟩,
   ⟨17, false, 65428, [], 0x0d8e⟩,
   ⟨17, false, 65420, [], 0x0d8e⟩,
   ⟨17, false, 65426, [], 0x0e8f13850000⟩,
   ⟨17, false, 65430, [], 0x1085⟩,
   ⟨17, false, 65422, [], 0x0e8d⟩,
   ⟨17, false, 65425, [], 0x108f13850000⟩,
   ⟨17, false, 65429, [], 0x0d8d⟩,
   ⟨17, false, 65421, [], 0x0d8e⟩,
   ⟨17, false, 65427, [], 0x0e8e⟩,
   ⟨17, false, 65419, [], 0x0c8e⟩,
   ⟨17, false, 65423, [], 0x0f8e⟩,
   ⟨17, true, 65424, [], 0x0f901485000013850000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p14l10batch0Ok : proved 197 823 14 10 at197p14l10batch0 := by
  apply History.verify_sound (p := prefix14p10u197) prefix14p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at197p14l10a18r65424 : Cell 197 823 14 10 18 false 65424 :=
  at197p14l10batch0Ok.1

theorem at197p14l10a18r65428 : Cell 197 823 14 10 18 false 65428 :=
  at197p14l10batch0Ok.2.1

theorem at197p14l10a18r65420 : Cell 197 823 14 10 18 false 65420 :=
  at197p14l10batch0Ok.2.2.1

theorem at197p14l10a18r65426 : Cell 197 823 14 10 18 false 65426 :=
  at197p14l10batch0Ok.2.2.2.1

theorem at197p14l10a18r65430 : Cell 197 823 14 10 18 false 65430 :=
  at197p14l10batch0Ok.2.2.2.2.1

theorem at197p14l10a18r65422 : Cell 197 823 14 10 18 false 65422 :=
  at197p14l10batch0Ok.2.2.2.2.2.1

theorem at197p14l10a18r65425 : Cell 197 823 14 10 18 false 65425 :=
  at197p14l10batch0Ok.2.2.2.2.2.2.1

theorem at197p14l10a18r65429 : Cell 197 823 14 10 18 false 65429 :=
  at197p14l10batch0Ok.2.2.2.2.2.2.2.1

theorem at197p14l10a18r65421 : Cell 197 823 14 10 18 false 65421 :=
  at197p14l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at197p14l10a18r65427 : Cell 197 823 14 10 18 false 65427 :=
  at197p14l10batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at197p14l10a18r65419 : Cell 197 823 14 10 18 false 65419 :=
  at197p14l10batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at197p14l10a18r65423 : Cell 197 823 14 10 18 false 65423 :=
  at197p14l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at197p14l10m18r65424 : Cell 197 823 14 10 18 true 65424 :=
  at197p14l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

private def at197p14l10batch1 : List Branch :=
  [⟨17, true, 65428, [], 0x0e8e⟩,
   ⟨17, true, 65420, [], 0x0d8e⟩,
   ⟨17, true, 65426, [], 0x009219850000188500001785000016850000158500001485000013850000⟩,
   ⟨17, true, 65430, [], 0x0d8d⟩,
   ⟨17, true, 65422, [], 0x0e8e⟩,
   ⟨17, true, 65425, [], 0x0e911785000016850000158500001485000013850000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p14l10batch1Ok : proved 197 823 14 10 at197p14l10batch1 := by
  apply History.verify_sound (p := prefix14p10u197) prefix14p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at197p14l10m18r65428 : Cell 197 823 14 10 18 true 65428 :=
  at197p14l10batch1Ok.1

theorem at197p14l10m18r65420 : Cell 197 823 14 10 18 true 65420 :=
  at197p14l10batch1Ok.2.1

theorem at197p14l10m18r65426 : Cell 197 823 14 10 18 true 65426 :=
  at197p14l10batch1Ok.2.2.1

theorem at197p14l10m18r65430 : Cell 197 823 14 10 18 true 65430 :=
  at197p14l10batch1Ok.2.2.2.1

theorem at197p14l10m18r65422 : Cell 197 823 14 10 18 true 65422 :=
  at197p14l10batch1Ok.2.2.2.2.1

theorem at197p14l10m18r65425 : Cell 197 823 14 10 18 true 65425 :=
  at197p14l10batch1Ok.2.2.2.2.2.1

private def at197p14l10batch2 : List Branch :=
  [⟨17, true, 65429, [], 0x0f8b⟩,
   ⟨17, true, 65421, [], 0x0e8e⟩,
   ⟨17, true, 65427, [], 0x0e9016850000158500001485000013850000⟩,
   ⟨17, true, 65419, [], 0x0d8c⟩,
   ⟨17, true, 65423, [], 0x0f8f1485000013850000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p14l10batch2Ok : proved 197 823 14 10 at197p14l10batch2 := by
  apply History.verify_sound (p := prefix14p10u197) prefix14p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at197p14l10m18r65429 : Cell 197 823 14 10 18 true 65429 :=
  at197p14l10batch2Ok.1

theorem at197p14l10m18r65421 : Cell 197 823 14 10 18 true 65421 :=
  at197p14l10batch2Ok.2.1

theorem at197p14l10m18r65427 : Cell 197 823 14 10 18 true 65427 :=
  at197p14l10batch2Ok.2.2.1

theorem at197p14l10m18r65419 : Cell 197 823 14 10 18 true 65419 :=
  at197p14l10batch2Ok.2.2.2.1

theorem at197p14l10m18r65423 : Cell 197 823 14 10 18 true 65423 :=
  at197p14l10batch2Ok.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
