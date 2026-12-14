module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBE

/-! # The unmarked estimate at binary skip 109 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at109p0l13batch0 : List Branch :=
  [⟨8, true, 3, [], 0x0b540b5400000c520c5200000c550c52000000000000⟩,
   ⟨11, true, 659, [], 0x0c52⟩,
   ⟨10, true, 371, [], 0x0b54⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p0l13batch0Ok : proved 109 644 0 13 at109p0l13batch0 := by
  apply History.verify_sound (p := prefix0p13u109) prefix0p13u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at109p0l13m9r3 : Cell 109 644 0 13 9 true 3 :=
  at109p0l13batch0Ok.1

theorem at109p0l13m12r659 : Cell 109 644 0 13 12 true 659 :=
  at109p0l13batch0Ok.2.1

theorem at109p0l13m11r371 : Cell 109 644 0 13 11 true 371 :=
  at109p0l13batch0Ok.2.2.1

private def at109p1l13batch0 : List Branch :=
  [⟨8, true, 3, [], 0x0b510b5400000b540d510d5100000c51000000000000⟩,
   ⟨11, true, 659, [], 0x0c51⟩,
   ⟨10, true, 371, [], 0x0b52⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p1l13batch0Ok : proved 109 644 1 13 at109p1l13batch0 := by
  apply History.verify_sound (p := prefix1p13u109) prefix1p13u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at109p1l13m9r3 : Cell 109 644 1 13 9 true 3 :=
  at109p1l13batch0Ok.1

theorem at109p1l13m12r659 : Cell 109 644 1 13 12 true 659 :=
  at109p1l13batch0Ok.2.1

theorem at109p1l13m11r371 : Cell 109 644 1 13 11 true 371 :=
  at109p1l13batch0Ok.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
