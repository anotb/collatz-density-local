module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBL
public import Level.Count.Angles.PrefixBN
public import Level.Count.Angles.PrefixZ

/-! # The unmarked estimate at binary skip 181 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at181p14l10batch0 : List Branch :=
  [⟨17, true, 65434, [], 0x0e84⟩,
   ⟨17, true, 65433, [], 0x0c8919810000187b0000177b0000167b0000157b0000147b0000137b0000⟩,
   ⟨17, true, 65435, [], 0x0d85137b0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p14l10batch0Ok : proved 181 823 14 10 at181p14l10batch0 := by
  apply History.verify_sound (p := prefix14p10u181) prefix14p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at181p14l10m18r65434 : Cell 181 823 14 10 18 true 65434 :=
  at181p14l10batch0Ok.1

theorem at181p14l10m18r65433 : Cell 181 823 14 10 18 true 65433 :=
  at181p14l10batch0Ok.2.1

theorem at181p14l10m18r65435 : Cell 181 823 14 10 18 true 65435 :=
  at181p14l10batch0Ok.2.2.1

private def at181p15l10batch0 : List Branch :=
  [⟨17, true, 65434, [], 0x0e83⟩,
   ⟨17, true, 65433, [], 0x0e84⟩,
   ⟨17, true, 65435, [], 0x0d84⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p15l10batch0Ok : proved 181 823 15 10 at181p15l10batch0 := by
  apply History.verify_sound (p := prefix15p10u181) prefix15p10u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at181p15l10m18r65434 : Cell 181 823 15 10 18 true 65434 :=
  at181p15l10batch0Ok.1

theorem at181p15l10m18r65433 : Cell 181 823 15 10 18 true 65433 :=
  at181p15l10batch0Ok.2.1

theorem at181p15l10m18r65435 : Cell 181 823 15 10 18 true 65435 :=
  at181p15l10batch0Ok.2.2.1

private def at181p7l9batch0 : List Branch :=
  [⟨17, false, 65432, [], 0x0d83⟩,
   ⟨17, false, 65436, [], 0x0d83⟩,
   ⟨17, false, 65450, [], 0x0f7b⟩,
   ⟨17, false, 65434, [], 0x0e83⟩,
   ⟨17, false, 65430, [], 0x0d82⟩,
   ⟨17, false, 65433, [], 0x0d84⟩,
   ⟨17, false, 65429, [], 0x0c83⟩,
   ⟨17, false, 65437, [], 0x0c83⟩,
   ⟨17, false, 65435, [], 0x0d84⟩,
   ⟨17, false, 65431, [], 0x0d84⟩,
   ⟨17, true, 65432, [], 0x0e83⟩,
   ⟨17, true, 65428, [], 0x0c83⟩,
   ⟨17, true, 65436, [], 0x0e83⟩,
   ⟨11, true, 26, [], 0x0c7f⟩,
   ⟨17, true, 65430, [], 0x0d83⟩,
   ⟨17, true, 65438, [], 0x0c83⟩,
   ⟨17, true, 65429, [], 0x0c83⟩,
   ⟨17, true, 65437, [], 0x0f81⟩,
   ⟨13, true, 267, [], 0x0c7b⟩,
   ⟨17, true, 65431, [], 0x0e83⟩,
   ⟨15, true, 5135, [], 0x0d7b⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at181p7l9batch0Ok : proved 181 823 7 9 at181p7l9batch0 := by
  apply History.verify_sound (p := prefix7p9u181) prefix7p9u181Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at181p7l9a18r65432 : Cell 181 823 7 9 18 false 65432 :=
  at181p7l9batch0Ok.1

theorem at181p7l9a18r65436 : Cell 181 823 7 9 18 false 65436 :=
  at181p7l9batch0Ok.2.1

theorem at181p7l9a18r65450 : Cell 181 823 7 9 18 false 65450 :=
  at181p7l9batch0Ok.2.2.1

theorem at181p7l9a18r65434 : Cell 181 823 7 9 18 false 65434 :=
  at181p7l9batch0Ok.2.2.2.1

theorem at181p7l9a18r65430 : Cell 181 823 7 9 18 false 65430 :=
  at181p7l9batch0Ok.2.2.2.2.1

theorem at181p7l9a18r65433 : Cell 181 823 7 9 18 false 65433 :=
  at181p7l9batch0Ok.2.2.2.2.2.1

theorem at181p7l9a18r65429 : Cell 181 823 7 9 18 false 65429 :=
  at181p7l9batch0Ok.2.2.2.2.2.2.1

theorem at181p7l9a18r65437 : Cell 181 823 7 9 18 false 65437 :=
  at181p7l9batch0Ok.2.2.2.2.2.2.2.1

theorem at181p7l9a18r65435 : Cell 181 823 7 9 18 false 65435 :=
  at181p7l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at181p7l9a18r65431 : Cell 181 823 7 9 18 false 65431 :=
  at181p7l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at181p7l9m18r65432 : Cell 181 823 7 9 18 true 65432 :=
  at181p7l9batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at181p7l9m18r65428 : Cell 181 823 7 9 18 true 65428 :=
  at181p7l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p7l9m18r65436 : Cell 181 823 7 9 18 true 65436 :=
  at181p7l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p7l9m12r26 : Cell 181 823 7 9 12 true 26 :=
  at181p7l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p7l9m18r65430 : Cell 181 823 7 9 18 true 65430 :=
  at181p7l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p7l9m18r65438 : Cell 181 823 7 9 18 true 65438 :=
  at181p7l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p7l9m18r65429 : Cell 181 823 7 9 18 true 65429 :=
  at181p7l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p7l9m18r65437 : Cell 181 823 7 9 18 true 65437 :=
  at181p7l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p7l9m14r267 : Cell 181 823 7 9 14 true 267 :=
  at181p7l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p7l9m18r65431 : Cell 181 823 7 9 18 true 65431 :=
  at181p7l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p7l9m16r5135 : Cell 181 823 7 9 16 true 5135 :=
  at181p7l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at181p7l9m18r65434 : Cell 181 823 7 9 18 true 65434 :=
  (Cell.halves (i := 7) (l := 9) at181p14l10m18r65434 at181p15l10m18r65434)

theorem at181p7l9m18r65433 : Cell 181 823 7 9 18 true 65433 :=
  (Cell.halves (i := 7) (l := 9) at181p14l10m18r65433 at181p15l10m18r65433)

theorem at181p7l9m18r65435 : Cell 181 823 7 9 18 true 65435 :=
  (Cell.halves (i := 7) (l := 9) at181p14l10m18r65435 at181p15l10m18r65435)

end CollatzLocal.Narrow.TwinClaim
end
