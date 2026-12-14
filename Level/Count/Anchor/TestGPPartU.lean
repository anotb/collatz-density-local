module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBW
public import Level.Count.Angles.PrefixBY
public import Level.Count.Angles.PrefixAQ

/-! # The unmarked estimate at binary skip 197 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at197p22l10batch0 : List Branch :=
  [⟨17, false, 65426, [], 0x0d8e⟩,
   ⟨17, true, 65424, [], 0x0e8f13850000⟩,
   ⟨17, true, 65428, [], 0x0e8e13850000⟩,
   ⟨17, true, 65426, [], 0x00921785000016850000158500001485000013850000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p22l10batch0Ok : proved 197 823 22 10 at197p22l10batch0 := by
  apply History.verify_sound (p := prefix22p10u197) prefix22p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at197p22l10a18r65426 : Cell 197 823 22 10 18 false 65426 :=
  at197p22l10batch0Ok.1

theorem at197p22l10m18r65424 : Cell 197 823 22 10 18 true 65424 :=
  at197p22l10batch0Ok.2.1

theorem at197p22l10m18r65428 : Cell 197 823 22 10 18 true 65428 :=
  at197p22l10batch0Ok.2.2.1

theorem at197p22l10m18r65426 : Cell 197 823 22 10 18 true 65426 :=
  at197p22l10batch0Ok.2.2.2.1

private def at197p22l10batch1 : List Branch :=
  [⟨17, true, 65425, [], 0x009219850000188500001785000016850000158500001485000013850000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p22l10batch1Ok : proved 197 823 22 10 at197p22l10batch1 := by
  apply History.verify_sound (p := prefix22p10u197) prefix22p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at197p22l10m18r65425 : Cell 197 823 22 10 18 true 65425 :=
  at197p22l10batch1Ok.1

private def at197p23l10batch0 : List Branch :=
  [⟨17, false, 65426, [], 0x0e8d⟩,
   ⟨17, true, 65424, [], 0x0e8e⟩,
   ⟨17, true, 65428, [], 0x0e8e⟩,
   ⟨17, true, 65426, [], 0x0f8e⟩,
   ⟨17, true, 65425, [], 0x0f8e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p23l10batch0Ok : proved 197 823 23 10 at197p23l10batch0 := by
  apply History.verify_sound (p := prefix23p10u197) prefix23p10u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at197p23l10a18r65426 : Cell 197 823 23 10 18 false 65426 :=
  at197p23l10batch0Ok.1

theorem at197p23l10m18r65424 : Cell 197 823 23 10 18 true 65424 :=
  at197p23l10batch0Ok.2.1

theorem at197p23l10m18r65428 : Cell 197 823 23 10 18 true 65428 :=
  at197p23l10batch0Ok.2.2.1

theorem at197p23l10m18r65426 : Cell 197 823 23 10 18 true 65426 :=
  at197p23l10batch0Ok.2.2.2.1

theorem at197p23l10m18r65425 : Cell 197 823 23 10 18 true 65425 :=
  at197p23l10batch0Ok.2.2.2.2.1

private def at197p11l9batch0 : List Branch :=
  [⟨17, false, 65424, [], 0x0f8d⟩,
   ⟨17, false, 65428, [], 0x0d8d⟩,
   ⟨17, false, 65422, [], 0x0e8d⟩,
   ⟨17, false, 65425, [], 0x0e8e⟩,
   ⟨17, false, 65429, [], 0x0c8d⟩,
   ⟨17, false, 65421, [], 0x0d8e⟩,
   ⟨17, false, 65427, [], 0x0d8e⟩,
   ⟨17, false, 65423, [], 0x0e8e⟩,
   ⟨17, true, 65420, [], 0x0c8e⟩,
   ⟨17, true, 65430, [], 0x0d8d⟩,
   ⟨17, true, 65422, [], 0x0e8c⟩,
   ⟨17, true, 65429, [], 0x0e8c⟩,
   ⟨17, true, 65421, [], 0x0d8e⟩,
   ⟨17, true, 65427, [], 0x118e⟩,
   ⟨17, true, 65423, [], 0x0e8e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p11l9batch0Ok : proved 197 823 11 9 at197p11l9batch0 := by
  apply History.verify_sound (p := prefix11p9u197) prefix11p9u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at197p11l9a18r65424 : Cell 197 823 11 9 18 false 65424 :=
  at197p11l9batch0Ok.1

theorem at197p11l9a18r65428 : Cell 197 823 11 9 18 false 65428 :=
  at197p11l9batch0Ok.2.1

theorem at197p11l9a18r65422 : Cell 197 823 11 9 18 false 65422 :=
  at197p11l9batch0Ok.2.2.1

theorem at197p11l9a18r65425 : Cell 197 823 11 9 18 false 65425 :=
  at197p11l9batch0Ok.2.2.2.1

theorem at197p11l9a18r65429 : Cell 197 823 11 9 18 false 65429 :=
  at197p11l9batch0Ok.2.2.2.2.1

theorem at197p11l9a18r65421 : Cell 197 823 11 9 18 false 65421 :=
  at197p11l9batch0Ok.2.2.2.2.2.1

theorem at197p11l9a18r65427 : Cell 197 823 11 9 18 false 65427 :=
  at197p11l9batch0Ok.2.2.2.2.2.2.1

theorem at197p11l9a18r65423 : Cell 197 823 11 9 18 false 65423 :=
  at197p11l9batch0Ok.2.2.2.2.2.2.2.1

theorem at197p11l9m18r65420 : Cell 197 823 11 9 18 true 65420 :=
  at197p11l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at197p11l9m18r65430 : Cell 197 823 11 9 18 true 65430 :=
  at197p11l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at197p11l9m18r65422 : Cell 197 823 11 9 18 true 65422 :=
  at197p11l9batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at197p11l9m18r65429 : Cell 197 823 11 9 18 true 65429 :=
  at197p11l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at197p11l9m18r65421 : Cell 197 823 11 9 18 true 65421 :=
  at197p11l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at197p11l9m18r65427 : Cell 197 823 11 9 18 true 65427 :=
  at197p11l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at197p11l9m18r65423 : Cell 197 823 11 9 18 true 65423 :=
  at197p11l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at197p11l9a18r65426 : Cell 197 823 11 9 18 false 65426 :=
  (Cell.halves (i := 11) (l := 9) at197p22l10a18r65426 at197p23l10a18r65426)

theorem at197p11l9m18r65424 : Cell 197 823 11 9 18 true 65424 :=
  (Cell.halves (i := 11) (l := 9) at197p22l10m18r65424 at197p23l10m18r65424)

theorem at197p11l9m18r65428 : Cell 197 823 11 9 18 true 65428 :=
  (Cell.halves (i := 11) (l := 9) at197p22l10m18r65428 at197p23l10m18r65428)

theorem at197p11l9m18r65426 : Cell 197 823 11 9 18 true 65426 :=
  (Cell.halves (i := 11) (l := 9) at197p22l10m18r65426 at197p23l10m18r65426)

theorem at197p11l9m18r65425 : Cell 197 823 11 9 18 true 65425 :=
  (Cell.halves (i := 11) (l := 9) at197p22l10m18r65425 at197p23l10m18r65425)

end CollatzLocal.Narrow.TwinClaim
end
