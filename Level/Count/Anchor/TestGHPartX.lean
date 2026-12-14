module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixS
public import Level.Count.Angles.PrefixX

/-! # The unmarked estimate at binary skip 189 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at189p6l7batch0 : List Branch :=
  [⟨17, false, 65432, [], 0x0c87⟩,
   ⟨17, false, 65430, [], 0x0c87⟩,
   ⟨17, false, 65429, [], 0x0d86⟩,
   ⟨17, false, 65427, [], 0x0c87⟩,
   ⟨17, false, 65431, [], 0x0d86⟩,
   ⟨17, true, 65432, [], 0x0d87⟩,
   ⟨17, true, 65428, [], 0x0d88⟩,
   ⟨17, true, 65426, [], 0x0f82⟩,
   ⟨17, true, 65430, [], 0x0d88⟩,
   ⟨17, true, 65429, [], 0x0d87⟩,
   ⟨17, true, 65431, [], 0x0e87⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p6l7batch0Ok : proved 189 823 6 7 at189p6l7batch0 := by
  apply History.verify_sound (p := prefix6p7u189) prefix6p7u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at189p6l7a18r65432 : Cell 189 823 6 7 18 false 65432 :=
  at189p6l7batch0Ok.1

theorem at189p6l7a18r65430 : Cell 189 823 6 7 18 false 65430 :=
  at189p6l7batch0Ok.2.1

theorem at189p6l7a18r65429 : Cell 189 823 6 7 18 false 65429 :=
  at189p6l7batch0Ok.2.2.1

theorem at189p6l7a18r65427 : Cell 189 823 6 7 18 false 65427 :=
  at189p6l7batch0Ok.2.2.2.1

theorem at189p6l7a18r65431 : Cell 189 823 6 7 18 false 65431 :=
  at189p6l7batch0Ok.2.2.2.2.1

theorem at189p6l7m18r65432 : Cell 189 823 6 7 18 true 65432 :=
  at189p6l7batch0Ok.2.2.2.2.2.1

theorem at189p6l7m18r65428 : Cell 189 823 6 7 18 true 65428 :=
  at189p6l7batch0Ok.2.2.2.2.2.2.1

theorem at189p6l7m18r65426 : Cell 189 823 6 7 18 true 65426 :=
  at189p6l7batch0Ok.2.2.2.2.2.2.2.1

theorem at189p6l7m18r65430 : Cell 189 823 6 7 18 true 65430 :=
  at189p6l7batch0Ok.2.2.2.2.2.2.2.2.1

theorem at189p6l7m18r65429 : Cell 189 823 6 7 18 true 65429 :=
  at189p6l7batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at189p6l7m18r65431 : Cell 189 823 6 7 18 true 65431 :=
  at189p6l7batch0Ok.2.2.2.2.2.2.2.2.2.2.1

private def at189p7l7batch0 : List Branch :=
  [⟨17, false, 65432, [], 0x0c86⟩,
   ⟨17, false, 65430, [], 0x0c86⟩,
   ⟨17, false, 65429, [], 0x0c87⟩,
   ⟨17, false, 65427, [], 0x0c84⟩,
   ⟨17, false, 65431, [], 0x0c87⟩,
   ⟨17, true, 65432, [], 0x0c88⟩,
   ⟨17, true, 65428, [], 0x0c87⟩,
   ⟨17, true, 65426, [], 0x0c87⟩,
   ⟨17, true, 65430, [], 0x0d87⟩,
   ⟨17, true, 65429, [], 0x0c87⟩,
   ⟨17, true, 65431, [], 0x0d87⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at189p7l7batch0Ok : proved 189 823 7 7 at189p7l7batch0 := by
  apply History.verify_sound (p := prefix7p7u189) prefix7p7u189Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at189p7l7a18r65432 : Cell 189 823 7 7 18 false 65432 :=
  at189p7l7batch0Ok.1

theorem at189p7l7a18r65430 : Cell 189 823 7 7 18 false 65430 :=
  at189p7l7batch0Ok.2.1

theorem at189p7l7a18r65429 : Cell 189 823 7 7 18 false 65429 :=
  at189p7l7batch0Ok.2.2.1

theorem at189p7l7a18r65427 : Cell 189 823 7 7 18 false 65427 :=
  at189p7l7batch0Ok.2.2.2.1

theorem at189p7l7a18r65431 : Cell 189 823 7 7 18 false 65431 :=
  at189p7l7batch0Ok.2.2.2.2.1

theorem at189p7l7m18r65432 : Cell 189 823 7 7 18 true 65432 :=
  at189p7l7batch0Ok.2.2.2.2.2.1

theorem at189p7l7m18r65428 : Cell 189 823 7 7 18 true 65428 :=
  at189p7l7batch0Ok.2.2.2.2.2.2.1

theorem at189p7l7m18r65426 : Cell 189 823 7 7 18 true 65426 :=
  at189p7l7batch0Ok.2.2.2.2.2.2.2.1

theorem at189p7l7m18r65430 : Cell 189 823 7 7 18 true 65430 :=
  at189p7l7batch0Ok.2.2.2.2.2.2.2.2.1

theorem at189p7l7m18r65429 : Cell 189 823 7 7 18 true 65429 :=
  at189p7l7batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at189p7l7m18r65431 : Cell 189 823 7 7 18 true 65431 :=
  at189p7l7batch0Ok.2.2.2.2.2.2.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
