module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixCI
public import Level.Count.Angles.PrefixAN
public import Level.Count.Anchor.TestFBPartS
public import Level.Count.Angles.PrefixBW
public import Level.Count.Angles.PrefixBY
public import Level.Count.Angles.PrefixAQ

/-! # The unmarked estimate at binary skip 157 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at157p21l10batch0 : List Branch :=
  [⟨17, true, 65448, [], 0x0e74⟩,
   ⟨17, true, 65446, [], 0x0e76136b0000⟩,
   ⟨17, true, 65445, [], 0x0d77157300000d760000136b0000⟩,
   ⟨17, true, 65447, [], 0x0d77166b0000156b0000146b0000136b0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p21l10batch0Ok : proved 157 802 21 10 at157p21l10batch0 := by
  apply History.verify_sound (p := prefix21p10u157) prefix21p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at157p21l10m18r65448 : Cell 157 802 21 10 18 true 65448 :=
  at157p21l10batch0Ok.1

theorem at157p21l10m18r65446 : Cell 157 802 21 10 18 true 65446 :=
  at157p21l10batch0Ok.2.1

theorem at157p21l10m18r65445 : Cell 157 802 21 10 18 true 65445 :=
  at157p21l10batch0Ok.2.2.1

theorem at157p21l10m18r65447 : Cell 157 802 21 10 18 true 65447 :=
  at157p21l10batch0Ok.2.2.2.1

private def at157p10l9batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0b75⟩,
   ⟨17, false, 65448, [], 0x0e73⟩,
   ⟨17, false, 65444, [], 0x0e73⟩,
   ⟨17, false, 65442, [], 0x0c74⟩,
   ⟨17, false, 65450, [], 0x0c73⟩,
   ⟨17, false, 65446, [], 0x0e74⟩,
   ⟨17, false, 65449, [], 0x0d74⟩,
   ⟨17, false, 65445, [], 0x0e74⟩,
   ⟨17, false, 65443, [], 0x0c74⟩,
   ⟨17, false, 65451, [], 0x0f6b⟩,
   ⟨17, false, 65447, [], 0x0e74⟩,
   ⟨17, true, 65444, [], 0x0e74⟩,
   ⟨17, true, 65442, [], 0x0d72⟩,
   ⟨17, true, 65450, [], 0x0d74⟩,
   ⟨17, true, 65441, [], 0x0c73⟩,
   ⟨17, true, 65449, [], 0x0e74⟩,
   ⟨17, true, 65443, [], 0x0e72⟩,
   ⟨17, true, 65451, [], 0x0c74⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p10l9batch0Ok : proved 157 802 10 9 at157p10l9batch0 := by
  apply History.verify_sound (p := prefix10p9u157) prefix10p9u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at157p10l9a18r65440 : Cell 157 802 10 9 18 false 65440 :=
  at157p10l9batch0Ok.1

theorem at157p10l9a18r65448 : Cell 157 802 10 9 18 false 65448 :=
  at157p10l9batch0Ok.2.1

theorem at157p10l9a18r65444 : Cell 157 802 10 9 18 false 65444 :=
  at157p10l9batch0Ok.2.2.1

theorem at157p10l9a18r65442 : Cell 157 802 10 9 18 false 65442 :=
  at157p10l9batch0Ok.2.2.2.1

theorem at157p10l9a18r65450 : Cell 157 802 10 9 18 false 65450 :=
  at157p10l9batch0Ok.2.2.2.2.1

theorem at157p10l9a18r65446 : Cell 157 802 10 9 18 false 65446 :=
  at157p10l9batch0Ok.2.2.2.2.2.1

theorem at157p10l9a18r65449 : Cell 157 802 10 9 18 false 65449 :=
  at157p10l9batch0Ok.2.2.2.2.2.2.1

theorem at157p10l9a18r65445 : Cell 157 802 10 9 18 false 65445 :=
  at157p10l9batch0Ok.2.2.2.2.2.2.2.1

theorem at157p10l9a18r65443 : Cell 157 802 10 9 18 false 65443 :=
  at157p10l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at157p10l9a18r65451 : Cell 157 802 10 9 18 false 65451 :=
  at157p10l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at157p10l9a18r65447 : Cell 157 802 10 9 18 false 65447 :=
  at157p10l9batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at157p10l9m18r65444 : Cell 157 802 10 9 18 true 65444 :=
  at157p10l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at157p10l9m18r65442 : Cell 157 802 10 9 18 true 65442 :=
  at157p10l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at157p10l9m18r65450 : Cell 157 802 10 9 18 true 65450 :=
  at157p10l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at157p10l9m18r65441 : Cell 157 802 10 9 18 true 65441 :=
  at157p10l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at157p10l9m18r65449 : Cell 157 802 10 9 18 true 65449 :=
  at157p10l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at157p10l9m18r65443 : Cell 157 802 10 9 18 true 65443 :=
  at157p10l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at157p10l9m18r65451 : Cell 157 802 10 9 18 true 65451 :=
  at157p10l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at157p10l9m18r65448 : Cell 157 802 10 9 18 true 65448 :=
  (Cell.halves (i := 10) (l := 9) at157p20l10m18r65448 at157p21l10m18r65448)

theorem at157p10l9m18r65446 : Cell 157 802 10 9 18 true 65446 :=
  (Cell.halves (i := 10) (l := 9) at157p20l10m18r65446 at157p21l10m18r65446)

theorem at157p10l9m18r65445 : Cell 157 802 10 9 18 true 65445 :=
  (Cell.halves (i := 10) (l := 9) at157p20l10m18r65445 at157p21l10m18r65445)

theorem at157p10l9m18r65447 : Cell 157 802 10 9 18 true 65447 :=
  (Cell.halves (i := 10) (l := 9) at157p20l10m18r65447 at157p21l10m18r65447)

private def at157p22l10batch0 : List Branch :=
  [⟨17, false, 65446, [], 0x0e73⟩,
   ⟨17, false, 65447, [], 0x0e73⟩,
   ⟨17, true, 65448, [], 0x0e75⟩,
   ⟨17, true, 65446, [], 0x0e75⟩,
   ⟨17, true, 65447, [], 0x0e75⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p22l10batch0Ok : proved 157 802 22 10 at157p22l10batch0 := by
  apply History.verify_sound (p := prefix22p10u157) prefix22p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at157p22l10a18r65446 : Cell 157 802 22 10 18 false 65446 :=
  at157p22l10batch0Ok.1

theorem at157p22l10a18r65447 : Cell 157 802 22 10 18 false 65447 :=
  at157p22l10batch0Ok.2.1

theorem at157p22l10m18r65448 : Cell 157 802 22 10 18 true 65448 :=
  at157p22l10batch0Ok.2.2.1

theorem at157p22l10m18r65446 : Cell 157 802 22 10 18 true 65446 :=
  at157p22l10batch0Ok.2.2.2.1

theorem at157p22l10m18r65447 : Cell 157 802 22 10 18 true 65447 :=
  at157p22l10batch0Ok.2.2.2.2.1

private def at157p23l10batch0 : List Branch :=
  [⟨17, false, 65446, [], 0x0c75⟩,
   ⟨17, false, 65447, [], 0x0c75⟩,
   ⟨17, true, 65448, [], 0x0e74⟩,
   ⟨17, true, 65446, [], 0x0d76146b0000136b0000⟩,
   ⟨17, true, 65447, [], 0x0e75⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p23l10batch0Ok : proved 157 802 23 10 at157p23l10batch0 := by
  apply History.verify_sound (p := prefix23p10u157) prefix23p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩

theorem at157p23l10a18r65446 : Cell 157 802 23 10 18 false 65446 :=
  at157p23l10batch0Ok.1

theorem at157p23l10a18r65447 : Cell 157 802 23 10 18 false 65447 :=
  at157p23l10batch0Ok.2.1

theorem at157p23l10m18r65448 : Cell 157 802 23 10 18 true 65448 :=
  at157p23l10batch0Ok.2.2.1

theorem at157p23l10m18r65446 : Cell 157 802 23 10 18 true 65446 :=
  at157p23l10batch0Ok.2.2.2.1

theorem at157p23l10m18r65447 : Cell 157 802 23 10 18 true 65447 :=
  at157p23l10batch0Ok.2.2.2.2.1

private def at157p11l9batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0c71⟩,
   ⟨17, false, 65448, [], 0x0d74⟩,
   ⟨17, false, 65444, [], 0x0d74⟩,
   ⟨17, false, 65442, [], 0x0c74⟩,
   ⟨17, false, 65450, [], 0x0c74⟩,
   ⟨17, false, 65449, [], 0x0e71⟩,
   ⟨17, false, 65445, [], 0x0d74⟩,
   ⟨17, false, 65443, [], 0x0c74⟩,
   ⟨17, false, 65451, [], 0x0e6b⟩,
   ⟨17, true, 65444, [], 0x0e74⟩,
   ⟨17, true, 65442, [], 0x0c74⟩,
   ⟨17, true, 65450, [], 0x0d74⟩,
   ⟨17, true, 65441, [], 0x0c74⟩,
   ⟨17, true, 65449, [], 0x0e75⟩,
   ⟨17, true, 65445, [], 0x0f74⟩,
   ⟨17, true, 65443, [], 0x0d74⟩,
   ⟨17, true, 65451, [], 0x0c73⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p11l9batch0Ok : proved 157 802 11 9 at157p11l9batch0 := by
  apply History.verify_sound (p := prefix11p9u157) prefix11p9u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at157p11l9a18r65440 : Cell 157 802 11 9 18 false 65440 :=
  at157p11l9batch0Ok.1

theorem at157p11l9a18r65448 : Cell 157 802 11 9 18 false 65448 :=
  at157p11l9batch0Ok.2.1

theorem at157p11l9a18r65444 : Cell 157 802 11 9 18 false 65444 :=
  at157p11l9batch0Ok.2.2.1

theorem at157p11l9a18r65442 : Cell 157 802 11 9 18 false 65442 :=
  at157p11l9batch0Ok.2.2.2.1

theorem at157p11l9a18r65450 : Cell 157 802 11 9 18 false 65450 :=
  at157p11l9batch0Ok.2.2.2.2.1

theorem at157p11l9a18r65449 : Cell 157 802 11 9 18 false 65449 :=
  at157p11l9batch0Ok.2.2.2.2.2.1

theorem at157p11l9a18r65445 : Cell 157 802 11 9 18 false 65445 :=
  at157p11l9batch0Ok.2.2.2.2.2.2.1

theorem at157p11l9a18r65443 : Cell 157 802 11 9 18 false 65443 :=
  at157p11l9batch0Ok.2.2.2.2.2.2.2.1

theorem at157p11l9a18r65451 : Cell 157 802 11 9 18 false 65451 :=
  at157p11l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at157p11l9m18r65444 : Cell 157 802 11 9 18 true 65444 :=
  at157p11l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at157p11l9m18r65442 : Cell 157 802 11 9 18 true 65442 :=
  at157p11l9batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at157p11l9m18r65450 : Cell 157 802 11 9 18 true 65450 :=
  at157p11l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at157p11l9m18r65441 : Cell 157 802 11 9 18 true 65441 :=
  at157p11l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at157p11l9m18r65449 : Cell 157 802 11 9 18 true 65449 :=
  at157p11l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at157p11l9m18r65445 : Cell 157 802 11 9 18 true 65445 :=
  at157p11l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at157p11l9m18r65443 : Cell 157 802 11 9 18 true 65443 :=
  at157p11l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at157p11l9m18r65451 : Cell 157 802 11 9 18 true 65451 :=
  at157p11l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at157p11l9a18r65446 : Cell 157 802 11 9 18 false 65446 :=
  (Cell.halves (i := 11) (l := 9) at157p22l10a18r65446 at157p23l10a18r65446)

theorem at157p11l9a18r65447 : Cell 157 802 11 9 18 false 65447 :=
  (Cell.halves (i := 11) (l := 9) at157p22l10a18r65447 at157p23l10a18r65447)

theorem at157p11l9m18r65448 : Cell 157 802 11 9 18 true 65448 :=
  (Cell.halves (i := 11) (l := 9) at157p22l10m18r65448 at157p23l10m18r65448)

theorem at157p11l9m18r65446 : Cell 157 802 11 9 18 true 65446 :=
  (Cell.halves (i := 11) (l := 9) at157p22l10m18r65446 at157p23l10m18r65446)

theorem at157p11l9m18r65447 : Cell 157 802 11 9 18 true 65447 :=
  (Cell.halves (i := 11) (l := 9) at157p22l10m18r65447 at157p23l10m18r65447)

end CollatzLocal.Narrow.TwinClaim
end
