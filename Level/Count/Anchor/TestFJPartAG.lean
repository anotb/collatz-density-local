module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixDN
public import Level.Count.Angles.PrefixDO
public import Level.Count.Angles.PrefixAT
public import Level.Count.Angles.PrefixAV
public import Level.Count.Angles.PrefixS
public import Level.Count.Angles.PrefixDL
public import Level.Count.Angles.PrefixDM
public import Level.Count.Angles.PrefixX

/-! # The unmarked estimate at binary skip 165 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at165p24l9batch0 : List Branch :=
  [⟨17, false, 65442, [], 0x0c79⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p24l9batch0Ok : proved 165 802 24 9 at165p24l9batch0 := by
  apply History.verify_sound (p := prefix24p9u165) prefix24p9u165Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at165p24l9a18r65442 : Cell 165 802 24 9 18 false 65442 :=
  at165p24l9batch0Ok.1

private def at165p25l9batch0 : List Branch :=
  [⟨17, false, 65442, [], 0x0d75⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p25l9batch0Ok : proved 165 802 25 9 at165p25l9batch0 := by
  apply History.verify_sound (p := prefix25p9u165) prefix25p9u165Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at165p25l9a18r65442 : Cell 165 802 25 9 18 false 65442 :=
  at165p25l9batch0Ok.1

private def at165p12l8batch0 : List Branch :=
  [⟨17, false, 65443, [], 0x0d77⟩,
   ⟨17, true, 65444, [], 0x0e79⟩,
   ⟨17, true, 65442, [], 0x0e79⟩,
   ⟨17, true, 65441, [], 0x0d79⟩,
   ⟨17, true, 65445, [], 0x0e78⟩,
   ⟨17, true, 65443, [], 0x0e78⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p12l8batch0Ok : proved 165 802 12 8 at165p12l8batch0 := by
  apply History.verify_sound (p := prefix12p8u165) prefix12p8u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at165p12l8a18r65443 : Cell 165 802 12 8 18 false 65443 :=
  at165p12l8batch0Ok.1

theorem at165p12l8m18r65444 : Cell 165 802 12 8 18 true 65444 :=
  at165p12l8batch0Ok.2.1

theorem at165p12l8m18r65442 : Cell 165 802 12 8 18 true 65442 :=
  at165p12l8batch0Ok.2.2.1

theorem at165p12l8m18r65441 : Cell 165 802 12 8 18 true 65441 :=
  at165p12l8batch0Ok.2.2.2.1

theorem at165p12l8m18r65445 : Cell 165 802 12 8 18 true 65445 :=
  at165p12l8batch0Ok.2.2.2.2.1

theorem at165p12l8m18r65443 : Cell 165 802 12 8 18 true 65443 :=
  at165p12l8batch0Ok.2.2.2.2.2.1

theorem at165p12l8a18r65442 : Cell 165 802 12 8 18 false 65442 :=
  (Cell.halves (i := 12) (l := 8) at165p24l9a18r65442 at165p25l9a18r65442)

private def at165p13l8batch0 : List Branch :=
  [⟨17, false, 65442, [], 0x0c79⟩,
   ⟨17, false, 65443, [], 0x0c79⟩,
   ⟨17, true, 65444, [], 0x0e78⟩,
   ⟨17, true, 65442, [], 0x0e77⟩,
   ⟨17, true, 65441, [], 0x0d78⟩,
   ⟨17, true, 65445, [], 0x0e76⟩,
   ⟨17, true, 65443, [], 0x0f77⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p13l8batch0Ok : proved 165 802 13 8 at165p13l8batch0 := by
  apply History.verify_sound (p := prefix13p8u165) prefix13p8u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at165p13l8a18r65442 : Cell 165 802 13 8 18 false 65442 :=
  at165p13l8batch0Ok.1

theorem at165p13l8a18r65443 : Cell 165 802 13 8 18 false 65443 :=
  at165p13l8batch0Ok.2.1

theorem at165p13l8m18r65444 : Cell 165 802 13 8 18 true 65444 :=
  at165p13l8batch0Ok.2.2.1

theorem at165p13l8m18r65442 : Cell 165 802 13 8 18 true 65442 :=
  at165p13l8batch0Ok.2.2.2.1

theorem at165p13l8m18r65441 : Cell 165 802 13 8 18 true 65441 :=
  at165p13l8batch0Ok.2.2.2.2.1

theorem at165p13l8m18r65445 : Cell 165 802 13 8 18 true 65445 :=
  at165p13l8batch0Ok.2.2.2.2.2.1

theorem at165p13l8m18r65443 : Cell 165 802 13 8 18 true 65443 :=
  at165p13l8batch0Ok.2.2.2.2.2.2.1

private def at165p6l7batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0d78⟩,
   ⟨17, false, 65444, [], 0x0e78⟩,
   ⟨17, false, 65446, [], 0x0c78⟩,
   ⟨17, false, 65438, [], 0x0c78⟩,
   ⟨17, false, 65441, [], 0x0e78⟩,
   ⟨17, false, 65445, [], 0x0e77⟩,
   ⟨17, false, 65439, [], 0x0c78⟩,
   ⟨17, true, 65440, [], 0x0e78⟩,
   ⟨17, true, 65446, [], 0x0e78⟩,
   ⟨17, true, 65447, [], 0x0e76⟩,
   ⟨17, true, 65439, [], 0x0d78⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p6l7batch0Ok : proved 165 802 6 7 at165p6l7batch0 := by
  apply History.verify_sound (p := prefix6p7u165) prefix6p7u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at165p6l7a18r65440 : Cell 165 802 6 7 18 false 65440 :=
  at165p6l7batch0Ok.1

theorem at165p6l7a18r65444 : Cell 165 802 6 7 18 false 65444 :=
  at165p6l7batch0Ok.2.1

theorem at165p6l7a18r65446 : Cell 165 802 6 7 18 false 65446 :=
  at165p6l7batch0Ok.2.2.1

theorem at165p6l7a18r65438 : Cell 165 802 6 7 18 false 65438 :=
  at165p6l7batch0Ok.2.2.2.1

theorem at165p6l7a18r65441 : Cell 165 802 6 7 18 false 65441 :=
  at165p6l7batch0Ok.2.2.2.2.1

theorem at165p6l7a18r65445 : Cell 165 802 6 7 18 false 65445 :=
  at165p6l7batch0Ok.2.2.2.2.2.1

theorem at165p6l7a18r65439 : Cell 165 802 6 7 18 false 65439 :=
  at165p6l7batch0Ok.2.2.2.2.2.2.1

theorem at165p6l7m18r65440 : Cell 165 802 6 7 18 true 65440 :=
  at165p6l7batch0Ok.2.2.2.2.2.2.2.1

theorem at165p6l7m18r65446 : Cell 165 802 6 7 18 true 65446 :=
  at165p6l7batch0Ok.2.2.2.2.2.2.2.2.1

theorem at165p6l7m18r65447 : Cell 165 802 6 7 18 true 65447 :=
  at165p6l7batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at165p6l7m18r65439 : Cell 165 802 6 7 18 true 65439 :=
  at165p6l7batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at165p6l7a18r65442 : Cell 165 802 6 7 18 false 65442 :=
  (Cell.halves (i := 6) (l := 7) at165p12l8a18r65442 at165p13l8a18r65442)

theorem at165p6l7a18r65443 : Cell 165 802 6 7 18 false 65443 :=
  (Cell.halves (i := 6) (l := 7) at165p12l8a18r65443 at165p13l8a18r65443)

theorem at165p6l7m18r65444 : Cell 165 802 6 7 18 true 65444 :=
  (Cell.halves (i := 6) (l := 7) at165p12l8m18r65444 at165p13l8m18r65444)

theorem at165p6l7m18r65442 : Cell 165 802 6 7 18 true 65442 :=
  (Cell.halves (i := 6) (l := 7) at165p12l8m18r65442 at165p13l8m18r65442)

theorem at165p6l7m18r65441 : Cell 165 802 6 7 18 true 65441 :=
  (Cell.halves (i := 6) (l := 7) at165p12l8m18r65441 at165p13l8m18r65441)

theorem at165p6l7m18r65445 : Cell 165 802 6 7 18 true 65445 :=
  (Cell.halves (i := 6) (l := 7) at165p12l8m18r65445 at165p13l8m18r65445)

theorem at165p6l7m18r65443 : Cell 165 802 6 7 18 true 65443 :=
  (Cell.halves (i := 6) (l := 7) at165p12l8m18r65443 at165p13l8m18r65443)

private def at165p14l8batch0 : List Branch :=
  [⟨17, true, 65444, [], 0x0d79⟩,
   ⟨17, true, 65443, [], 0x0d79⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p14l8batch0Ok : proved 165 802 14 8 at165p14l8batch0 := by
  apply History.verify_sound (p := prefix14p8u165) prefix14p8u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at165p14l8m18r65444 : Cell 165 802 14 8 18 true 65444 :=
  at165p14l8batch0Ok.1

theorem at165p14l8m18r65443 : Cell 165 802 14 8 18 true 65443 :=
  at165p14l8batch0Ok.2.1

private def at165p15l8batch0 : List Branch :=
  [⟨17, true, 65444, [], 0x0d77⟩,
   ⟨17, true, 65443, [], 0x0d78⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p15l8batch0Ok : proved 165 802 15 8 at165p15l8batch0 := by
  apply History.verify_sound (p := prefix15p8u165) prefix15p8u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at165p15l8m18r65444 : Cell 165 802 15 8 18 true 65444 :=
  at165p15l8batch0Ok.1

theorem at165p15l8m18r65443 : Cell 165 802 15 8 18 true 65443 :=
  at165p15l8batch0Ok.2.1

private def at165p7l7batch0 : List Branch :=
  [⟨17, false, 65440, [], 0x0c78⟩,
   ⟨17, false, 65444, [], 0x0d78⟩,
   ⟨17, false, 65442, [], 0x0d78⟩,
   ⟨17, false, 65446, [], 0x0c78⟩,
   ⟨17, false, 65438, [], 0x0d74⟩,
   ⟨17, false, 65441, [], 0x0d77⟩,
   ⟨17, false, 65445, [], 0x0c78⟩,
   ⟨17, false, 65443, [], 0x0d78⟩,
   ⟨17, false, 65439, [], 0x0c76⟩,
   ⟨17, true, 65440, [], 0x0e77⟩,
   ⟨17, true, 65442, [], 0x0f78⟩,
   ⟨17, true, 65446, [], 0x0e77⟩,
   ⟨17, true, 65441, [], 0x0e78⟩,
   ⟨17, true, 65445, [], 0x0e78⟩,
   ⟨17, true, 65447, [], 0x0c78⟩,
   ⟨17, true, 65439, [], 0x0c78⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at165p7l7batch0Ok : proved 165 802 7 7 at165p7l7batch0 := by
  apply History.verify_sound (p := prefix7p7u165) prefix7p7u165Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at165p7l7a18r65440 : Cell 165 802 7 7 18 false 65440 :=
  at165p7l7batch0Ok.1

theorem at165p7l7a18r65444 : Cell 165 802 7 7 18 false 65444 :=
  at165p7l7batch0Ok.2.1

theorem at165p7l7a18r65442 : Cell 165 802 7 7 18 false 65442 :=
  at165p7l7batch0Ok.2.2.1

theorem at165p7l7a18r65446 : Cell 165 802 7 7 18 false 65446 :=
  at165p7l7batch0Ok.2.2.2.1

theorem at165p7l7a18r65438 : Cell 165 802 7 7 18 false 65438 :=
  at165p7l7batch0Ok.2.2.2.2.1

theorem at165p7l7a18r65441 : Cell 165 802 7 7 18 false 65441 :=
  at165p7l7batch0Ok.2.2.2.2.2.1

theorem at165p7l7a18r65445 : Cell 165 802 7 7 18 false 65445 :=
  at165p7l7batch0Ok.2.2.2.2.2.2.1

theorem at165p7l7a18r65443 : Cell 165 802 7 7 18 false 65443 :=
  at165p7l7batch0Ok.2.2.2.2.2.2.2.1

theorem at165p7l7a18r65439 : Cell 165 802 7 7 18 false 65439 :=
  at165p7l7batch0Ok.2.2.2.2.2.2.2.2.1

theorem at165p7l7m18r65440 : Cell 165 802 7 7 18 true 65440 :=
  at165p7l7batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at165p7l7m18r65442 : Cell 165 802 7 7 18 true 65442 :=
  at165p7l7batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at165p7l7m18r65446 : Cell 165 802 7 7 18 true 65446 :=
  at165p7l7batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at165p7l7m18r65441 : Cell 165 802 7 7 18 true 65441 :=
  at165p7l7batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at165p7l7m18r65445 : Cell 165 802 7 7 18 true 65445 :=
  at165p7l7batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at165p7l7m18r65447 : Cell 165 802 7 7 18 true 65447 :=
  at165p7l7batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at165p7l7m18r65439 : Cell 165 802 7 7 18 true 65439 :=
  at165p7l7batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at165p7l7m18r65444 : Cell 165 802 7 7 18 true 65444 :=
  (Cell.halves (i := 7) (l := 7) at165p14l8m18r65444 at165p15l8m18r65444)

theorem at165p7l7m18r65443 : Cell 165 802 7 7 18 true 65443 :=
  (Cell.halves (i := 7) (l := 7) at165p14l8m18r65443 at165p15l8m18r65443)

end CollatzLocal.Narrow.TwinClaim
end
