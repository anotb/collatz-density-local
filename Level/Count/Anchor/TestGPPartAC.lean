module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAC
public import Level.Count.Angles.PrefixAG

/-! # The unmarked estimate at binary skip 197 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at197p8l7batch0 : List Branch :=
  [⟨17, true, 65428, [], 0x0c8c⟩,
   ⟨17, true, 65426, [], 0x0d8c⟩,
   ⟨17, true, 65425, [], 0x0e8a⟩,
   ⟨17, true, 65427, [], 0x0e8a⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p8l7batch0Ok : proved 197 823 8 7 at197p8l7batch0 := by
  apply History.verify_sound (p := prefix8p7u197) prefix8p7u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at197p8l7m18r65428 : Cell 197 823 8 7 18 true 65428 :=
  at197p8l7batch0Ok.1

theorem at197p8l7m18r65426 : Cell 197 823 8 7 18 true 65426 :=
  at197p8l7batch0Ok.2.1

theorem at197p8l7m18r65425 : Cell 197 823 8 7 18 true 65425 :=
  at197p8l7batch0Ok.2.2.1

theorem at197p8l7m18r65427 : Cell 197 823 8 7 18 true 65427 :=
  at197p8l7batch0Ok.2.2.2.1

private def at197p9l7batch0 : List Branch :=
  [⟨17, true, 65428, [], 0x0c8b⟩,
   ⟨17, true, 65426, [], 0x0d8b⟩,
   ⟨17, true, 65425, [], 0x0c8c⟩,
   ⟨17, true, 65427, [], 0x0c8c⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at197p9l7batch0Ok : proved 197 823 9 7 at197p9l7batch0 := by
  apply History.verify_sound (p := prefix9p7u197) prefix9p7u197Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at197p9l7m18r65428 : Cell 197 823 9 7 18 true 65428 :=
  at197p9l7batch0Ok.1

theorem at197p9l7m18r65426 : Cell 197 823 9 7 18 true 65426 :=
  at197p9l7batch0Ok.2.1

theorem at197p9l7m18r65425 : Cell 197 823 9 7 18 true 65425 :=
  at197p9l7batch0Ok.2.2.1

theorem at197p9l7m18r65427 : Cell 197 823 9 7 18 true 65427 :=
  at197p9l7batch0Ok.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
