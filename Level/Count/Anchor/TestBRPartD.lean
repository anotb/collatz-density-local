module

public import Level.Count.Estimate.TwinClaimGroup

/-! # The unmarked estimate at binary skip 69 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at69p24l10batch0 : List Branch :=
  [⟨17, true, 65493, [], 0x37⟩]

set_option maxHeartbeats 22000000 in
private theorem at69p24l10batch0Ok : proved 69 644 24 10 at69p24l10batch0 := by
  apply verify_sound (p := (warm 24 10 69)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at69p24l10m18r65493 : Cell 69 644 24 10 18 true 65493 :=
  at69p24l10batch0Ok.1

private def at69p25l10batch0 : List Branch :=
  [⟨17, true, 65493, [], 0x3e⟩]

set_option maxHeartbeats 22000000 in
private theorem at69p25l10batch0Ok : proved 69 644 25 10 at69p25l10batch0 := by
  apply verify_sound (p := (warm 25 10 69)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at69p25l10m18r65493 : Cell 69 644 25 10 18 true 65493 :=
  at69p25l10batch0Ok.1

private def at69p13l9batch0 : List Branch :=
  [⟨17, true, 65493, [], 0x3d⟩]

set_option maxHeartbeats 22000000 in
private theorem at69p13l9batch0Ok : proved 69 644 13 9 at69p13l9batch0 := by
  apply verify_sound (p := (warm 13 9 69)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at69p13l9m18r65493 : Cell 69 644 13 9 18 true 65493 :=
  at69p13l9batch0Ok.1

private def at69p6l8batch0 : List Branch :=
  [⟨11, true, 982, [], 0x38⟩]

set_option maxHeartbeats 22000000 in
private theorem at69p6l8batch0Ok : proved 69 644 6 8 at69p6l8batch0 := by
  apply verify_sound (p := (warm 6 8 69)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at69p6l8m12r982 : Cell 69 644 6 8 12 true 982 :=
  at69p6l8batch0Ok.1

theorem at69p6l8m18r65493 : Cell 69 644 6 8 18 true 65493 :=
  (Cell.halves (i := 6) (l := 8) (Cell.halves (i := 12) (l := 9) at69p24l10m18r65493 at69p25l10m18r65493) at69p13l9m18r65493)

private def at69p7l8batch0 : List Branch :=
  [⟨11, true, 982, [], 0x35⟩,
   ⟨17, true, 65493, [], 0x3c⟩]

set_option maxHeartbeats 22000000 in
private theorem at69p7l8batch0Ok : proved 69 644 7 8 at69p7l8batch0 := by
  apply verify_sound (p := (warm 7 8 69)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at69p7l8m12r982 : Cell 69 644 7 8 12 true 982 :=
  at69p7l8batch0Ok.1

theorem at69p7l8m18r65493 : Cell 69 644 7 8 18 true 65493 :=
  at69p7l8batch0Ok.2.1

end CollatzLocal.Narrow.TwinClaim
end
