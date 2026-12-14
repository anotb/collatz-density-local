module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAT
public import Level.Count.Angles.PrefixAV
public import Level.Count.Angles.PrefixS
public import Level.Count.Angles.PrefixX

/-! # The unmarked estimate at binary skip 157 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at157p12l8batch0 : List Branch :=
  [⟨17, false, 65447, [], 0x0d70⟩,
   ⟨17, true, 65448, [], 0x0c74⟩,
   ⟨17, true, 65447, [], 0x0e72⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p12l8batch0Ok : proved 157 802 12 8 at157p12l8batch0 := by
  apply History.verify_sound (p := prefix12p8u157) prefix12p8u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at157p12l8a18r65447 : Cell 157 802 12 8 18 false 65447 :=
  at157p12l8batch0Ok.1

theorem at157p12l8m18r65448 : Cell 157 802 12 8 18 true 65448 :=
  at157p12l8batch0Ok.2.1

theorem at157p12l8m18r65447 : Cell 157 802 12 8 18 true 65447 :=
  at157p12l8batch0Ok.2.2.1

private def at157p13l8batch0 : List Branch :=
  [⟨17, false, 65447, [], 0x0c73⟩,
   ⟨17, true, 65448, [], 0x0d72⟩,
   ⟨17, true, 65447, [], 0x0c74⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p13l8batch0Ok : proved 157 802 13 8 at157p13l8batch0 := by
  apply History.verify_sound (p := prefix13p8u157) prefix13p8u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at157p13l8a18r65447 : Cell 157 802 13 8 18 false 65447 :=
  at157p13l8batch0Ok.1

theorem at157p13l8m18r65448 : Cell 157 802 13 8 18 true 65448 :=
  at157p13l8batch0Ok.2.1

theorem at157p13l8m18r65447 : Cell 157 802 13 8 18 true 65447 :=
  at157p13l8batch0Ok.2.2.1

private def at157p6l7batch0 : List Branch :=
  [⟨17, false, 65448, [], 0x0c73⟩,
   ⟨17, false, 65444, [], 0x0d71⟩,
   ⟨17, false, 65446, [], 0x0d73⟩,
   ⟨17, false, 65449, [], 0x0c73⟩,
   ⟨17, false, 65445, [], 0x0c73⟩,
   ⟨17, false, 65443, [], 0x0c73⟩,
   ⟨17, true, 65444, [], 0x0d73⟩,
   ⟨17, true, 65450, [], 0x0e71⟩,
   ⟨17, true, 65446, [], 0x0e73⟩,
   ⟨17, true, 65449, [], 0x0e73⟩,
   ⟨17, true, 65445, [], 0x0e72⟩,
   ⟨17, true, 65443, [], 0x0c73⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p6l7batch0Ok : proved 157 802 6 7 at157p6l7batch0 := by
  apply History.verify_sound (p := prefix6p7u157) prefix6p7u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at157p6l7a18r65448 : Cell 157 802 6 7 18 false 65448 :=
  at157p6l7batch0Ok.1

theorem at157p6l7a18r65444 : Cell 157 802 6 7 18 false 65444 :=
  at157p6l7batch0Ok.2.1

theorem at157p6l7a18r65446 : Cell 157 802 6 7 18 false 65446 :=
  at157p6l7batch0Ok.2.2.1

theorem at157p6l7a18r65449 : Cell 157 802 6 7 18 false 65449 :=
  at157p6l7batch0Ok.2.2.2.1

theorem at157p6l7a18r65445 : Cell 157 802 6 7 18 false 65445 :=
  at157p6l7batch0Ok.2.2.2.2.1

theorem at157p6l7a18r65443 : Cell 157 802 6 7 18 false 65443 :=
  at157p6l7batch0Ok.2.2.2.2.2.1

theorem at157p6l7m18r65444 : Cell 157 802 6 7 18 true 65444 :=
  at157p6l7batch0Ok.2.2.2.2.2.2.1

theorem at157p6l7m18r65450 : Cell 157 802 6 7 18 true 65450 :=
  at157p6l7batch0Ok.2.2.2.2.2.2.2.1

theorem at157p6l7m18r65446 : Cell 157 802 6 7 18 true 65446 :=
  at157p6l7batch0Ok.2.2.2.2.2.2.2.2.1

theorem at157p6l7m18r65449 : Cell 157 802 6 7 18 true 65449 :=
  at157p6l7batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at157p6l7m18r65445 : Cell 157 802 6 7 18 true 65445 :=
  at157p6l7batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at157p6l7m18r65443 : Cell 157 802 6 7 18 true 65443 :=
  at157p6l7batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at157p6l7a18r65447 : Cell 157 802 6 7 18 false 65447 :=
  (Cell.halves (i := 6) (l := 7) at157p12l8a18r65447 at157p13l8a18r65447)

theorem at157p6l7m18r65448 : Cell 157 802 6 7 18 true 65448 :=
  (Cell.halves (i := 6) (l := 7) at157p12l8m18r65448 at157p13l8m18r65448)

theorem at157p6l7m18r65447 : Cell 157 802 6 7 18 true 65447 :=
  (Cell.halves (i := 6) (l := 7) at157p12l8m18r65447 at157p13l8m18r65447)

private def at157p7l7batch0 : List Branch :=
  [⟨17, false, 65448, [], 0x0c73⟩,
   ⟨17, false, 65444, [], 0x0b73⟩,
   ⟨17, false, 65446, [], 0x0c72⟩,
   ⟨17, false, 65449, [], 0x0c72⟩,
   ⟨17, false, 65445, [], 0x0c73⟩,
   ⟨17, false, 65443, [], 0x0c6f⟩,
   ⟨17, false, 65447, [], 0x0c73⟩,
   ⟨17, true, 65448, [], 0x0d73⟩,
   ⟨17, true, 65444, [], 0x0c73⟩,
   ⟨17, true, 65450, [], 0x0c73⟩,
   ⟨17, true, 65446, [], 0x0e72⟩,
   ⟨17, true, 65449, [], 0x0d72⟩,
   ⟨17, true, 65445, [], 0x0c73⟩,
   ⟨17, true, 65443, [], 0x0c71⟩,
   ⟨17, true, 65447, [], 0x0d73⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p7l7batch0Ok : proved 157 802 7 7 at157p7l7batch0 := by
  apply History.verify_sound (p := prefix7p7u157) prefix7p7u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at157p7l7a18r65448 : Cell 157 802 7 7 18 false 65448 :=
  at157p7l7batch0Ok.1

theorem at157p7l7a18r65444 : Cell 157 802 7 7 18 false 65444 :=
  at157p7l7batch0Ok.2.1

theorem at157p7l7a18r65446 : Cell 157 802 7 7 18 false 65446 :=
  at157p7l7batch0Ok.2.2.1

theorem at157p7l7a18r65449 : Cell 157 802 7 7 18 false 65449 :=
  at157p7l7batch0Ok.2.2.2.1

theorem at157p7l7a18r65445 : Cell 157 802 7 7 18 false 65445 :=
  at157p7l7batch0Ok.2.2.2.2.1

theorem at157p7l7a18r65443 : Cell 157 802 7 7 18 false 65443 :=
  at157p7l7batch0Ok.2.2.2.2.2.1

theorem at157p7l7a18r65447 : Cell 157 802 7 7 18 false 65447 :=
  at157p7l7batch0Ok.2.2.2.2.2.2.1

theorem at157p7l7m18r65448 : Cell 157 802 7 7 18 true 65448 :=
  at157p7l7batch0Ok.2.2.2.2.2.2.2.1

theorem at157p7l7m18r65444 : Cell 157 802 7 7 18 true 65444 :=
  at157p7l7batch0Ok.2.2.2.2.2.2.2.2.1

theorem at157p7l7m18r65450 : Cell 157 802 7 7 18 true 65450 :=
  at157p7l7batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at157p7l7m18r65446 : Cell 157 802 7 7 18 true 65446 :=
  at157p7l7batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at157p7l7m18r65449 : Cell 157 802 7 7 18 true 65449 :=
  at157p7l7batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at157p7l7m18r65445 : Cell 157 802 7 7 18 true 65445 :=
  at157p7l7batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at157p7l7m18r65443 : Cell 157 802 7 7 18 true 65443 :=
  at157p7l7batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at157p7l7m18r65447 : Cell 157 802 7 7 18 true 65447 :=
  at157p7l7batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
