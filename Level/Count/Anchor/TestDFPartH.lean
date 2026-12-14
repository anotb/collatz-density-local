module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixW
public import Level.Count.Angles.PrefixAB

/-! # The unmarked estimate at binary skip 109 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at109p6l12batch0 : List Branch :=
  [⟨16, false, 32700, [], 0x0b57⟩,
   ⟨16, false, 32702, [], 0x0b59145400001350000012500000⟩,
   ⟨16, true, 32704, [], 0x0d57⟩,
   ⟨16, true, 32702, [], 0x0d56⟩,
   ⟨16, true, 32701, [], 0x0c57⟩,
   ⟨16, true, 32703, [], 0x0e56⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p6l12batch0Ok : proved 109 644 6 12 at109p6l12batch0 := by
  apply History.verify_sound (p := prefix6p12u109) prefix6p12u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at109p6l12a17r32700 : Cell 109 644 6 12 17 false 32700 :=
  at109p6l12batch0Ok.1

theorem at109p6l12a17r32702 : Cell 109 644 6 12 17 false 32702 :=
  at109p6l12batch0Ok.2.1

theorem at109p6l12m17r32704 : Cell 109 644 6 12 17 true 32704 :=
  at109p6l12batch0Ok.2.2.1

theorem at109p6l12m17r32702 : Cell 109 644 6 12 17 true 32702 :=
  at109p6l12batch0Ok.2.2.2.1

theorem at109p6l12m17r32701 : Cell 109 644 6 12 17 true 32701 :=
  at109p6l12batch0Ok.2.2.2.2.1

theorem at109p6l12m17r32703 : Cell 109 644 6 12 17 true 32703 :=
  at109p6l12batch0Ok.2.2.2.2.2.1

private def at109p7l12batch0 : List Branch :=
  [⟨16, false, 32700, [], 0x0c55⟩,
   ⟨16, false, 32702, [], 0x0c57⟩,
   ⟨16, true, 32704, [], 0x0c58⟩,
   ⟨16, true, 32702, [], 0x0c57⟩,
   ⟨16, true, 32701, [], 0x0b5812540000⟩,
   ⟨16, true, 32703, [], 0x0c58⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p7l12batch0Ok : proved 109 644 7 12 at109p7l12batch0 := by
  apply History.verify_sound (p := prefix7p12u109) prefix7p12u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩

theorem at109p7l12a17r32700 : Cell 109 644 7 12 17 false 32700 :=
  at109p7l12batch0Ok.1

theorem at109p7l12a17r32702 : Cell 109 644 7 12 17 false 32702 :=
  at109p7l12batch0Ok.2.1

theorem at109p7l12m17r32704 : Cell 109 644 7 12 17 true 32704 :=
  at109p7l12batch0Ok.2.2.1

theorem at109p7l12m17r32702 : Cell 109 644 7 12 17 true 32702 :=
  at109p7l12batch0Ok.2.2.2.1

theorem at109p7l12m17r32701 : Cell 109 644 7 12 17 true 32701 :=
  at109p7l12batch0Ok.2.2.2.2.1

theorem at109p7l12m17r32703 : Cell 109 644 7 12 17 true 32703 :=
  at109p7l12batch0Ok.2.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
