module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAA
public import Level.Count.Anchor.TestDFPartR

/-! # The unmarked estimate at binary skip 109 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at109p7l10batch0 : List Branch :=
  [⟨16, false, 32704, [], 0x0d56⟩,
   ⟨16, false, 32700, [], 0x0b56⟩,
   ⟨16, false, 32706, [], 0x0c56⟩,
   ⟨16, false, 32702, [], 0x0c56⟩,
   ⟨16, false, 32705, [], 0x0c56⟩,
   ⟨16, false, 32701, [], 0x0c55⟩,
   ⟨16, true, 32700, [], 0x0d55⟩,
   ⟨16, true, 32706, [], 0x0d56⟩,
   ⟨16, true, 32702, [], 0x0e56⟩,
   ⟨16, true, 32705, [], 0x0e56⟩,
   ⟨16, true, 32701, [], 0x0c56⟩,
   ⟨12, true, 71, [], 0x0d4e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p7l10batch0Ok : proved 109 644 7 10 at109p7l10batch0 := by
  apply History.verify_sound (p := prefix7p10u109) prefix7p10u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at109p7l10a17r32704 : Cell 109 644 7 10 17 false 32704 :=
  at109p7l10batch0Ok.1

theorem at109p7l10a17r32700 : Cell 109 644 7 10 17 false 32700 :=
  at109p7l10batch0Ok.2.1

theorem at109p7l10a17r32706 : Cell 109 644 7 10 17 false 32706 :=
  at109p7l10batch0Ok.2.2.1

theorem at109p7l10a17r32702 : Cell 109 644 7 10 17 false 32702 :=
  at109p7l10batch0Ok.2.2.2.1

theorem at109p7l10a17r32705 : Cell 109 644 7 10 17 false 32705 :=
  at109p7l10batch0Ok.2.2.2.2.1

theorem at109p7l10a17r32701 : Cell 109 644 7 10 17 false 32701 :=
  at109p7l10batch0Ok.2.2.2.2.2.1

theorem at109p7l10m17r32700 : Cell 109 644 7 10 17 true 32700 :=
  at109p7l10batch0Ok.2.2.2.2.2.2.1

theorem at109p7l10m17r32706 : Cell 109 644 7 10 17 true 32706 :=
  at109p7l10batch0Ok.2.2.2.2.2.2.2.1

theorem at109p7l10m17r32702 : Cell 109 644 7 10 17 true 32702 :=
  at109p7l10batch0Ok.2.2.2.2.2.2.2.2.1

theorem at109p7l10m17r32705 : Cell 109 644 7 10 17 true 32705 :=
  at109p7l10batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at109p7l10m17r32701 : Cell 109 644 7 10 17 true 32701 :=
  at109p7l10batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at109p7l10m13r71 : Cell 109 644 7 10 13 true 71 :=
  at109p7l10batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at109p7l10a17r32703 : Cell 109 644 7 10 17 false 32703 :=
  (Cell.halves (i := 7) (l := 10) at109p14l11a17r32703 at109p15l11a17r32703)

theorem at109p7l10m17r32704 : Cell 109 644 7 10 17 true 32704 :=
  (Cell.halves (i := 7) (l := 10) at109p14l11m17r32704 at109p15l11m17r32704)

theorem at109p7l10m17r32703 : Cell 109 644 7 10 17 true 32703 :=
  (Cell.halves (i := 7) (l := 10) at109p14l11m17r32703 at109p15l11m17r32703)

end CollatzLocal.Narrow.TwinClaim
end
