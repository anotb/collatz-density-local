module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixF
public import Level.Count.Angles.PrefixI

/-! # The unmarked estimate at binary skip 109 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at109p2l12batch0 : List Branch :=
  [⟨16, false, 32704, [], 0x0d57⟩,
   ⟨16, false, 32700, [], 0x0c57⟩,
   ⟨16, false, 32702, [], 0x0c58⟩,
   ⟨16, false, 32705, [], 0x0c57⟩,
   ⟨16, false, 32701, [], 0x0b59145500000c5800000c580000⟩,
   ⟨16, false, 32703, [], 0x0c5812500000⟩,
   ⟨16, true, 32704, [], 0x0e57⟩,
   ⟨16, true, 32700, [], 0x0c5812550000⟩,
   ⟨16, true, 32702, [], 0x0e57⟩,
   ⟨16, true, 32705, [], 0x0d57⟩,
   ⟨16, true, 32701, [], 0x0d57⟩,
   ⟨16, true, 32703, [], 0x0e57⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p2l12batch0Ok : proved 109 644 2 12 at109p2l12batch0 := by
  apply History.verify_sound (p := prefix2p12u109) prefix2p12u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at109p2l12a17r32704 : Cell 109 644 2 12 17 false 32704 :=
  at109p2l12batch0Ok.1

theorem at109p2l12a17r32700 : Cell 109 644 2 12 17 false 32700 :=
  at109p2l12batch0Ok.2.1

theorem at109p2l12a17r32702 : Cell 109 644 2 12 17 false 32702 :=
  at109p2l12batch0Ok.2.2.1

theorem at109p2l12a17r32705 : Cell 109 644 2 12 17 false 32705 :=
  at109p2l12batch0Ok.2.2.2.1

theorem at109p2l12a17r32701 : Cell 109 644 2 12 17 false 32701 :=
  at109p2l12batch0Ok.2.2.2.2.1

theorem at109p2l12a17r32703 : Cell 109 644 2 12 17 false 32703 :=
  at109p2l12batch0Ok.2.2.2.2.2.1

theorem at109p2l12m17r32704 : Cell 109 644 2 12 17 true 32704 :=
  at109p2l12batch0Ok.2.2.2.2.2.2.1

theorem at109p2l12m17r32700 : Cell 109 644 2 12 17 true 32700 :=
  at109p2l12batch0Ok.2.2.2.2.2.2.2.1

theorem at109p2l12m17r32702 : Cell 109 644 2 12 17 true 32702 :=
  at109p2l12batch0Ok.2.2.2.2.2.2.2.2.1

theorem at109p2l12m17r32705 : Cell 109 644 2 12 17 true 32705 :=
  at109p2l12batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at109p2l12m17r32701 : Cell 109 644 2 12 17 true 32701 :=
  at109p2l12batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at109p2l12m17r32703 : Cell 109 644 2 12 17 true 32703 :=
  at109p2l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

private def at109p3l12batch0 : List Branch :=
  [⟨16, false, 32704, [], 0x0d57⟩,
   ⟨16, false, 32700, [], 0x0c56⟩,
   ⟨16, false, 32702, [], 0x0d56⟩,
   ⟨16, false, 32705, [], 0x0c57⟩,
   ⟨16, false, 32701, [], 0x0c57⟩,
   ⟨16, false, 32703, [], 0x0d57⟩,
   ⟨16, true, 32704, [], 0x0d57⟩,
   ⟨16, true, 32700, [], 0x0c57⟩,
   ⟨16, true, 32702, [], 0x0c5812500000⟩,
   ⟨16, true, 32705, [], 0x0c57⟩,
   ⟨16, true, 32701, [], 0x0c57⟩,
   ⟨16, true, 32703, [], 0x0d5812500000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p3l12batch0Ok : proved 109 644 3 12 at109p3l12batch0 := by
  apply History.verify_sound (p := prefix3p12u109) prefix3p12u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at109p3l12a17r32704 : Cell 109 644 3 12 17 false 32704 :=
  at109p3l12batch0Ok.1

theorem at109p3l12a17r32700 : Cell 109 644 3 12 17 false 32700 :=
  at109p3l12batch0Ok.2.1

theorem at109p3l12a17r32702 : Cell 109 644 3 12 17 false 32702 :=
  at109p3l12batch0Ok.2.2.1

theorem at109p3l12a17r32705 : Cell 109 644 3 12 17 false 32705 :=
  at109p3l12batch0Ok.2.2.2.1

theorem at109p3l12a17r32701 : Cell 109 644 3 12 17 false 32701 :=
  at109p3l12batch0Ok.2.2.2.2.1

theorem at109p3l12a17r32703 : Cell 109 644 3 12 17 false 32703 :=
  at109p3l12batch0Ok.2.2.2.2.2.1

theorem at109p3l12m17r32704 : Cell 109 644 3 12 17 true 32704 :=
  at109p3l12batch0Ok.2.2.2.2.2.2.1

theorem at109p3l12m17r32700 : Cell 109 644 3 12 17 true 32700 :=
  at109p3l12batch0Ok.2.2.2.2.2.2.2.1

theorem at109p3l12m17r32702 : Cell 109 644 3 12 17 true 32702 :=
  at109p3l12batch0Ok.2.2.2.2.2.2.2.2.1

theorem at109p3l12m17r32705 : Cell 109 644 3 12 17 true 32705 :=
  at109p3l12batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at109p3l12m17r32701 : Cell 109 644 3 12 17 true 32701 :=
  at109p3l12batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at109p3l12m17r32703 : Cell 109 644 3 12 17 true 32703 :=
  at109p3l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
