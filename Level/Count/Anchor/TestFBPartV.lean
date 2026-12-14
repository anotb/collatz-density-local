module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixDK
public import Level.Count.Angles.PrefixCL
public import Level.Count.Angles.PrefixAU
public import Level.Count.Angles.PrefixBZ
public import Level.Count.Angles.PrefixCA
public import Level.Count.Angles.PrefixAW
public import Level.Count.Angles.PrefixAY
public import Level.Count.Angles.PrefixCP
public import Level.Count.Angles.PrefixCQ
public import Level.Count.Angles.PrefixAZ
public import Level.Count.Angles.PrefixY

/-! # The unmarked estimate at binary skip 157 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at157p24l10batch0 : List Branch :=
  [⟨17, true, 65448, [], 0x0e75⟩,
   ⟨17, true, 65446, [], 0x0e75⟩,
   ⟨17, true, 65447, [], 0x0e75136b0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p24l10batch0Ok : proved 157 802 24 10 at157p24l10batch0 := by
  apply History.verify_sound (p := prefix24p10u157) prefix24p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at157p24l10m18r65448 : Cell 157 802 24 10 18 true 65448 :=
  at157p24l10batch0Ok.1

theorem at157p24l10m18r65446 : Cell 157 802 24 10 18 true 65446 :=
  at157p24l10batch0Ok.2.1

theorem at157p24l10m18r65447 : Cell 157 802 24 10 18 true 65447 :=
  at157p24l10batch0Ok.2.2.1

private def at157p25l10batch0 : List Branch :=
  [⟨17, true, 65448, [], 0x0f73⟩,
   ⟨17, true, 65446, [], 0x0e74⟩,
   ⟨17, true, 65447, [], 0x0e75⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p25l10batch0Ok : proved 157 802 25 10 at157p25l10batch0 := by
  apply History.verify_sound (p := prefix25p10u157) prefix25p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at157p25l10m18r65448 : Cell 157 802 25 10 18 true 65448 :=
  at157p25l10batch0Ok.1

theorem at157p25l10m18r65446 : Cell 157 802 25 10 18 true 65446 :=
  at157p25l10batch0Ok.2.1

theorem at157p25l10m18r65447 : Cell 157 802 25 10 18 true 65447 :=
  at157p25l10batch0Ok.2.2.1

private def at157p12l9batch0 : List Branch :=
  [⟨17, false, 65448, [], 0x0d74⟩,
   ⟨17, false, 65444, [], 0x0c75⟩,
   ⟨17, false, 65450, [], 0x0c74⟩,
   ⟨17, false, 65446, [], 0x0d74⟩,
   ⟨17, false, 65449, [], 0x0c74⟩,
   ⟨17, false, 65445, [], 0x0e72⟩,
   ⟨17, false, 65447, [], 0x0d74⟩,
   ⟨17, true, 65444, [], 0x0e72⟩,
   ⟨17, true, 65450, [], 0x0d73⟩,
   ⟨17, true, 65449, [], 0x0e73⟩,
   ⟨17, true, 65445, [], 0x0e74⟩,
   ⟨17, true, 65443, [], 0x0d74⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p12l9batch0Ok : proved 157 802 12 9 at157p12l9batch0 := by
  apply History.verify_sound (p := prefix12p9u157) prefix12p9u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at157p12l9a18r65448 : Cell 157 802 12 9 18 false 65448 :=
  at157p12l9batch0Ok.1

theorem at157p12l9a18r65444 : Cell 157 802 12 9 18 false 65444 :=
  at157p12l9batch0Ok.2.1

theorem at157p12l9a18r65450 : Cell 157 802 12 9 18 false 65450 :=
  at157p12l9batch0Ok.2.2.1

theorem at157p12l9a18r65446 : Cell 157 802 12 9 18 false 65446 :=
  at157p12l9batch0Ok.2.2.2.1

theorem at157p12l9a18r65449 : Cell 157 802 12 9 18 false 65449 :=
  at157p12l9batch0Ok.2.2.2.2.1

theorem at157p12l9a18r65445 : Cell 157 802 12 9 18 false 65445 :=
  at157p12l9batch0Ok.2.2.2.2.2.1

theorem at157p12l9a18r65447 : Cell 157 802 12 9 18 false 65447 :=
  at157p12l9batch0Ok.2.2.2.2.2.2.1

theorem at157p12l9m18r65444 : Cell 157 802 12 9 18 true 65444 :=
  at157p12l9batch0Ok.2.2.2.2.2.2.2.1

theorem at157p12l9m18r65450 : Cell 157 802 12 9 18 true 65450 :=
  at157p12l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at157p12l9m18r65449 : Cell 157 802 12 9 18 true 65449 :=
  at157p12l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at157p12l9m18r65445 : Cell 157 802 12 9 18 true 65445 :=
  at157p12l9batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at157p12l9m18r65443 : Cell 157 802 12 9 18 true 65443 :=
  at157p12l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at157p12l9m18r65448 : Cell 157 802 12 9 18 true 65448 :=
  (Cell.halves (i := 12) (l := 9) at157p24l10m18r65448 at157p25l10m18r65448)

theorem at157p12l9m18r65446 : Cell 157 802 12 9 18 true 65446 :=
  (Cell.halves (i := 12) (l := 9) at157p24l10m18r65446 at157p25l10m18r65446)

theorem at157p12l9m18r65447 : Cell 157 802 12 9 18 true 65447 :=
  (Cell.halves (i := 12) (l := 9) at157p24l10m18r65447 at157p25l10m18r65447)

private def at157p26l10batch0 : List Branch :=
  [⟨17, false, 65448, [], 0x0c75⟩,
   ⟨17, true, 65447, [], 0x0e74⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p26l10batch0Ok : proved 157 802 26 10 at157p26l10batch0 := by
  apply History.verify_sound (p := prefix26p10u157) prefix26p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at157p26l10a18r65448 : Cell 157 802 26 10 18 false 65448 :=
  at157p26l10batch0Ok.1

theorem at157p26l10m18r65447 : Cell 157 802 26 10 18 true 65447 :=
  at157p26l10batch0Ok.2.1

private def at157p27l10batch0 : List Branch :=
  [⟨17, false, 65448, [], 0x0e71⟩,
   ⟨17, true, 65447, [], 0x0d75⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p27l10batch0Ok : proved 157 802 27 10 at157p27l10batch0 := by
  apply History.verify_sound (p := prefix27p10u157) prefix27p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at157p27l10a18r65448 : Cell 157 802 27 10 18 false 65448 :=
  at157p27l10batch0Ok.1

theorem at157p27l10m18r65447 : Cell 157 802 27 10 18 true 65447 :=
  at157p27l10batch0Ok.2.1

private def at157p13l9batch0 : List Branch :=
  [⟨17, false, 65444, [], 0x0c74⟩,
   ⟨17, false, 65450, [], 0x0c72⟩,
   ⟨17, false, 65446, [], 0x0d74⟩,
   ⟨17, false, 65449, [], 0x0c74⟩,
   ⟨17, false, 65445, [], 0x0d74⟩,
   ⟨17, false, 65447, [], 0x0d74⟩,
   ⟨17, true, 65448, [], 0x0e74⟩,
   ⟨17, true, 65444, [], 0x0d74⟩,
   ⟨17, true, 65450, [], 0x0c74⟩,
   ⟨17, true, 65446, [], 0x0f74⟩,
   ⟨17, true, 65449, [], 0x0e74⟩,
   ⟨17, true, 65445, [], 0x0f73⟩,
   ⟨17, true, 65443, [], 0x0c75⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p13l9batch0Ok : proved 157 802 13 9 at157p13l9batch0 := by
  apply History.verify_sound (p := prefix13p9u157) prefix13p9u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at157p13l9a18r65444 : Cell 157 802 13 9 18 false 65444 :=
  at157p13l9batch0Ok.1

theorem at157p13l9a18r65450 : Cell 157 802 13 9 18 false 65450 :=
  at157p13l9batch0Ok.2.1

theorem at157p13l9a18r65446 : Cell 157 802 13 9 18 false 65446 :=
  at157p13l9batch0Ok.2.2.1

theorem at157p13l9a18r65449 : Cell 157 802 13 9 18 false 65449 :=
  at157p13l9batch0Ok.2.2.2.1

theorem at157p13l9a18r65445 : Cell 157 802 13 9 18 false 65445 :=
  at157p13l9batch0Ok.2.2.2.2.1

theorem at157p13l9a18r65447 : Cell 157 802 13 9 18 false 65447 :=
  at157p13l9batch0Ok.2.2.2.2.2.1

theorem at157p13l9m18r65448 : Cell 157 802 13 9 18 true 65448 :=
  at157p13l9batch0Ok.2.2.2.2.2.2.1

theorem at157p13l9m18r65444 : Cell 157 802 13 9 18 true 65444 :=
  at157p13l9batch0Ok.2.2.2.2.2.2.2.1

theorem at157p13l9m18r65450 : Cell 157 802 13 9 18 true 65450 :=
  at157p13l9batch0Ok.2.2.2.2.2.2.2.2.1

theorem at157p13l9m18r65446 : Cell 157 802 13 9 18 true 65446 :=
  at157p13l9batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at157p13l9m18r65449 : Cell 157 802 13 9 18 true 65449 :=
  at157p13l9batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at157p13l9m18r65445 : Cell 157 802 13 9 18 true 65445 :=
  at157p13l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at157p13l9m18r65443 : Cell 157 802 13 9 18 true 65443 :=
  at157p13l9batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at157p13l9a18r65448 : Cell 157 802 13 9 18 false 65448 :=
  (Cell.halves (i := 13) (l := 9) at157p26l10a18r65448 at157p27l10a18r65448)

theorem at157p13l9m18r65447 : Cell 157 802 13 9 18 true 65447 :=
  (Cell.halves (i := 13) (l := 9) at157p26l10m18r65447 at157p27l10m18r65447)

private def at157p14l9batch0 : List Branch :=
  [⟨17, false, 65447, [], 0x0e72⟩,
   ⟨17, true, 65448, [], 0x0e75⟩,
   ⟨17, true, 65446, [], 0x0e75⟩,
   ⟨17, true, 65447, [], 0x0e74⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p14l9batch0Ok : proved 157 802 14 9 at157p14l9batch0 := by
  apply History.verify_sound (p := prefix14p9u157) prefix14p9u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at157p14l9a18r65447 : Cell 157 802 14 9 18 false 65447 :=
  at157p14l9batch0Ok.1

theorem at157p14l9m18r65448 : Cell 157 802 14 9 18 true 65448 :=
  at157p14l9batch0Ok.2.1

theorem at157p14l9m18r65446 : Cell 157 802 14 9 18 true 65446 :=
  at157p14l9batch0Ok.2.2.1

theorem at157p14l9m18r65447 : Cell 157 802 14 9 18 true 65447 :=
  at157p14l9batch0Ok.2.2.2.1

private def at157p30l10batch0 : List Branch :=
  [⟨17, true, 65447, [], 0x0c77156b0000146b0000136b0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p30l10batch0Ok : proved 157 802 30 10 at157p30l10batch0 := by
  apply History.verify_sound (p := prefix30p10u157) prefix30p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at157p30l10m18r65447 : Cell 157 802 30 10 18 true 65447 :=
  at157p30l10batch0Ok.1

private def at157p31l10batch0 : List Branch :=
  [⟨17, true, 65447, [], 0x0d75⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p31l10batch0Ok : proved 157 802 31 10 at157p31l10batch0 := by
  apply History.verify_sound (p := prefix31p10u157) prefix31p10u157Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at157p31l10m18r65447 : Cell 157 802 31 10 18 true 65447 :=
  at157p31l10batch0Ok.1

private def at157p15l9batch0 : List Branch :=
  [⟨17, false, 65447, [], 0x0c74⟩,
   ⟨17, true, 65448, [], 0x0e74⟩,
   ⟨17, true, 65446, [], 0x0f73⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p15l9batch0Ok : proved 157 802 15 9 at157p15l9batch0 := by
  apply History.verify_sound (p := prefix15p9u157) prefix15p9u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at157p15l9a18r65447 : Cell 157 802 15 9 18 false 65447 :=
  at157p15l9batch0Ok.1

theorem at157p15l9m18r65448 : Cell 157 802 15 9 18 true 65448 :=
  at157p15l9batch0Ok.2.1

theorem at157p15l9m18r65446 : Cell 157 802 15 9 18 true 65446 :=
  at157p15l9batch0Ok.2.2.1

theorem at157p15l9m18r65447 : Cell 157 802 15 9 18 true 65447 :=
  (Cell.halves (i := 15) (l := 9) at157p30l10m18r65447 at157p31l10m18r65447)

private def at157p7l8batch0 : List Branch :=
  [⟨17, false, 65448, [], 0x0d74⟩,
   ⟨17, false, 65444, [], 0x0d73⟩,
   ⟨17, false, 65450, [], 0x0c74⟩,
   ⟨17, false, 65446, [], 0x0f73⟩,
   ⟨17, false, 65449, [], 0x0d73⟩,
   ⟨17, false, 65445, [], 0x0e73⟩,
   ⟨17, true, 65444, [], 0x0e73⟩,
   ⟨17, true, 65450, [], 0x0d74⟩,
   ⟨17, true, 65449, [], 0x1173⟩,
   ⟨17, true, 65445, [], 0x0f74⟩,
   ⟨17, true, 65443, [], 0x0d73⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at157p7l8batch0Ok : proved 157 802 7 8 at157p7l8batch0 := by
  apply History.verify_sound (p := prefix7p8u157) prefix7p8u157Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at157p7l8a18r65448 : Cell 157 802 7 8 18 false 65448 :=
  at157p7l8batch0Ok.1

theorem at157p7l8a18r65444 : Cell 157 802 7 8 18 false 65444 :=
  at157p7l8batch0Ok.2.1

theorem at157p7l8a18r65450 : Cell 157 802 7 8 18 false 65450 :=
  at157p7l8batch0Ok.2.2.1

theorem at157p7l8a18r65446 : Cell 157 802 7 8 18 false 65446 :=
  at157p7l8batch0Ok.2.2.2.1

theorem at157p7l8a18r65449 : Cell 157 802 7 8 18 false 65449 :=
  at157p7l8batch0Ok.2.2.2.2.1

theorem at157p7l8a18r65445 : Cell 157 802 7 8 18 false 65445 :=
  at157p7l8batch0Ok.2.2.2.2.2.1

theorem at157p7l8m18r65444 : Cell 157 802 7 8 18 true 65444 :=
  at157p7l8batch0Ok.2.2.2.2.2.2.1

theorem at157p7l8m18r65450 : Cell 157 802 7 8 18 true 65450 :=
  at157p7l8batch0Ok.2.2.2.2.2.2.2.1

theorem at157p7l8m18r65449 : Cell 157 802 7 8 18 true 65449 :=
  at157p7l8batch0Ok.2.2.2.2.2.2.2.2.1

theorem at157p7l8m18r65445 : Cell 157 802 7 8 18 true 65445 :=
  at157p7l8batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at157p7l8m18r65443 : Cell 157 802 7 8 18 true 65443 :=
  at157p7l8batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at157p7l8a18r65447 : Cell 157 802 7 8 18 false 65447 :=
  (Cell.halves (i := 7) (l := 8) at157p14l9a18r65447 at157p15l9a18r65447)

theorem at157p7l8m18r65448 : Cell 157 802 7 8 18 true 65448 :=
  (Cell.halves (i := 7) (l := 8) at157p14l9m18r65448 at157p15l9m18r65448)

theorem at157p7l8m18r65446 : Cell 157 802 7 8 18 true 65446 :=
  (Cell.halves (i := 7) (l := 8) at157p14l9m18r65446 at157p15l9m18r65446)

theorem at157p7l8m18r65447 : Cell 157 802 7 8 18 true 65447 :=
  (Cell.halves (i := 7) (l := 8) at157p14l9m18r65447 at157p15l9m18r65447)

end CollatzLocal.Narrow.TwinClaim
end
