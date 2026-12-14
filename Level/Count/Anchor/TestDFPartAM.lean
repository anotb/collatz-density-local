module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixAP

/-! # The unmarked estimate at binary skip 109 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at109p11l8batch0 : List Branch :=
  [⟨16, false, 32704, [], 0x0a55⟩,
   ⟨16, false, 32706, [], 0x0a54⟩,
   ⟨16, false, 32705, [], 0x0a55⟩,
   ⟨16, false, 32703, [], 0x0a55⟩,
   ⟨16, true, 32704, [], 0x0b54⟩,
   ⟨16, true, 32706, [], 0x0c53⟩,
   ⟨16, true, 32702, [], 0x0a55⟩,
   ⟨16, true, 32705, [], 0x0c53⟩,
   ⟨11, true, 149, [], 0x0c4c⟩,
   ⟨16, true, 32701, [], 0x0a54⟩,
   ⟨16, true, 32707, [], 0x0b54⟩,
   ⟨16, true, 32703, [], 0x0b54⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p11l8batch0Ok : proved 109 644 11 8 at109p11l8batch0 := by
  apply History.verify_sound (p := prefix11p8u109) prefix11p8u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at109p11l8a17r32704 : Cell 109 644 11 8 17 false 32704 :=
  at109p11l8batch0Ok.1

theorem at109p11l8a17r32706 : Cell 109 644 11 8 17 false 32706 :=
  at109p11l8batch0Ok.2.1

theorem at109p11l8a17r32705 : Cell 109 644 11 8 17 false 32705 :=
  at109p11l8batch0Ok.2.2.1

theorem at109p11l8a17r32703 : Cell 109 644 11 8 17 false 32703 :=
  at109p11l8batch0Ok.2.2.2.1

theorem at109p11l8m17r32704 : Cell 109 644 11 8 17 true 32704 :=
  at109p11l8batch0Ok.2.2.2.2.1

theorem at109p11l8m17r32706 : Cell 109 644 11 8 17 true 32706 :=
  at109p11l8batch0Ok.2.2.2.2.2.1

theorem at109p11l8m17r32702 : Cell 109 644 11 8 17 true 32702 :=
  at109p11l8batch0Ok.2.2.2.2.2.2.1

theorem at109p11l8m17r32705 : Cell 109 644 11 8 17 true 32705 :=
  at109p11l8batch0Ok.2.2.2.2.2.2.2.1

theorem at109p11l8m12r149 : Cell 109 644 11 8 12 true 149 :=
  at109p11l8batch0Ok.2.2.2.2.2.2.2.2.1

theorem at109p11l8m17r32701 : Cell 109 644 11 8 17 true 32701 :=
  at109p11l8batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at109p11l8m17r32707 : Cell 109 644 11 8 17 true 32707 :=
  at109p11l8batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at109p11l8m17r32703 : Cell 109 644 11 8 17 true 32703 :=
  at109p11l8batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
