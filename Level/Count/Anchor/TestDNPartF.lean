module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixM
public import Level.Count.Angles.PrefixR

/-! # The unmarked estimate at binary skip 117 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at117p4l12batch0 : List Branch :=
  [⟨16, false, 32696, [], 0x0c5c⟩,
   ⟨16, false, 32700, [], 0x0d5c⟩,
   ⟨16, false, 32698, [], 0x0d5d⟩,
   ⟨16, false, 32697, [], 0x0d5c⟩,
   ⟨16, false, 32701, [], 0x0c5c⟩,
   ⟨16, false, 32699, [], 0x0e5c⟩,
   ⟨16, true, 32696, [], 0x0e5b⟩,
   ⟨16, true, 32692, [], 0x0b5d⟩,
   ⟨16, true, 32700, [], 0x0d5d1355000012550000⟩,
   ⟨16, true, 32698, [], 0x0d5d⟩,
   ⟨16, true, 32694, [], 0x0d5a⟩,
   ⟨16, true, 32697, [], 0x0d5c⟩,
   ⟨16, true, 32701, [], 0x0e5a⟩,
   ⟨16, true, 32699, [], 0x0e5d⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p4l12batch0Ok : proved 117 644 4 12 at117p4l12batch0 := by
  apply History.verify_sound (p := prefix4p12u117) prefix4p12u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at117p4l12a17r32696 : Cell 117 644 4 12 17 false 32696 :=
  at117p4l12batch0Ok.1

theorem at117p4l12a17r32700 : Cell 117 644 4 12 17 false 32700 :=
  at117p4l12batch0Ok.2.1

theorem at117p4l12a17r32698 : Cell 117 644 4 12 17 false 32698 :=
  at117p4l12batch0Ok.2.2.1

theorem at117p4l12a17r32697 : Cell 117 644 4 12 17 false 32697 :=
  at117p4l12batch0Ok.2.2.2.1

theorem at117p4l12a17r32701 : Cell 117 644 4 12 17 false 32701 :=
  at117p4l12batch0Ok.2.2.2.2.1

theorem at117p4l12a17r32699 : Cell 117 644 4 12 17 false 32699 :=
  at117p4l12batch0Ok.2.2.2.2.2.1

theorem at117p4l12m17r32696 : Cell 117 644 4 12 17 true 32696 :=
  at117p4l12batch0Ok.2.2.2.2.2.2.1

theorem at117p4l12m17r32692 : Cell 117 644 4 12 17 true 32692 :=
  at117p4l12batch0Ok.2.2.2.2.2.2.2.1

theorem at117p4l12m17r32700 : Cell 117 644 4 12 17 true 32700 :=
  at117p4l12batch0Ok.2.2.2.2.2.2.2.2.1

theorem at117p4l12m17r32698 : Cell 117 644 4 12 17 true 32698 :=
  at117p4l12batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at117p4l12m17r32694 : Cell 117 644 4 12 17 true 32694 :=
  at117p4l12batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at117p4l12m17r32697 : Cell 117 644 4 12 17 true 32697 :=
  at117p4l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at117p4l12m17r32701 : Cell 117 644 4 12 17 true 32701 :=
  at117p4l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at117p4l12m17r32699 : Cell 117 644 4 12 17 true 32699 :=
  at117p4l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private def at117p5l12batch0 : List Branch :=
  [⟨16, false, 32696, [], 0x0c5b⟩,
   ⟨16, false, 32700, [], 0x0c5d12550000⟩,
   ⟨16, false, 32698, [], 0x0d5c⟩,
   ⟨16, false, 32697, [], 0x0c5c⟩,
   ⟨16, false, 32701, [], 0x0e5a⟩,
   ⟨16, false, 32699, [], 0x0c5e145500001355000012550000⟩,
   ⟨16, true, 32696, [], 0x0c5c⟩,
   ⟨16, true, 32692, [], 0x0e58⟩,
   ⟨16, true, 32700, [], 0x0d5d⟩,
   ⟨16, true, 32698, [], 0x0e5c⟩,
   ⟨16, true, 32694, [], 0x0b5c⟩,
   ⟨16, true, 32697, [], 0x0d5c⟩,
   ⟨16, true, 32701, [], 0x0d5c⟩,
   ⟨16, true, 32699, [], 0x0e5d12550000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p5l12batch0Ok : proved 117 644 5 12 at117p5l12batch0 := by
  apply History.verify_sound (p := prefix5p12u117) prefix5p12u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at117p5l12a17r32696 : Cell 117 644 5 12 17 false 32696 :=
  at117p5l12batch0Ok.1

theorem at117p5l12a17r32700 : Cell 117 644 5 12 17 false 32700 :=
  at117p5l12batch0Ok.2.1

theorem at117p5l12a17r32698 : Cell 117 644 5 12 17 false 32698 :=
  at117p5l12batch0Ok.2.2.1

theorem at117p5l12a17r32697 : Cell 117 644 5 12 17 false 32697 :=
  at117p5l12batch0Ok.2.2.2.1

theorem at117p5l12a17r32701 : Cell 117 644 5 12 17 false 32701 :=
  at117p5l12batch0Ok.2.2.2.2.1

theorem at117p5l12a17r32699 : Cell 117 644 5 12 17 false 32699 :=
  at117p5l12batch0Ok.2.2.2.2.2.1

theorem at117p5l12m17r32696 : Cell 117 644 5 12 17 true 32696 :=
  at117p5l12batch0Ok.2.2.2.2.2.2.1

theorem at117p5l12m17r32692 : Cell 117 644 5 12 17 true 32692 :=
  at117p5l12batch0Ok.2.2.2.2.2.2.2.1

theorem at117p5l12m17r32700 : Cell 117 644 5 12 17 true 32700 :=
  at117p5l12batch0Ok.2.2.2.2.2.2.2.2.1

theorem at117p5l12m17r32698 : Cell 117 644 5 12 17 true 32698 :=
  at117p5l12batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at117p5l12m17r32694 : Cell 117 644 5 12 17 true 32694 :=
  at117p5l12batch0Ok.2.2.2.2.2.2.2.2.2.2.1

theorem at117p5l12m17r32697 : Cell 117 644 5 12 17 true 32697 :=
  at117p5l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem at117p5l12m17r32701 : Cell 117 644 5 12 17 true 32701 :=
  at117p5l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem at117p5l12m17r32699 : Cell 117 644 5 12 17 true 32699 :=
  at117p5l12batch0Ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
