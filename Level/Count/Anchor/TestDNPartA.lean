module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixBE

/-! # The unmarked estimate at binary skip 117 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at117p0l13batch0 : List Branch :=
  [⟨11, false, 548, [], 0x0c57⟩,
   ⟨13, false, 3193, [], 0x0d57⟩,
   ⟨10, true, 332, [], 0x0b59⟩,
   ⟨23, true, 4194236, [], 0x0e5e⟩,
   ⟨10, true, 142, [], 0x0b59⟩,
   ⟨6, true, 30, [], 0x0c590c5a00000c5a0c58000000000b590c5a0c590000000000000e5b0e5700000d5700000c5a00000c5a0c59000000000b590c570d570d57000000000000000000000b570b5700000b5a0b59000000000b590b5800000b590b590000000000000000⟩,
   ⟨11, true, 433, [], 0x0c5a⟩,
   ⟨9, true, 141, [], 0x0b590c570c5a00000000⟩,
   ⟨23, true, 4194237, [], 0x0e5d⟩,
   ⟨10, true, 139, [], 0x0b59⟩,
   ⟨23, true, 4194235, [], 0x0d5f⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p0l13batch0Ok : proved 117 644 0 13 at117p0l13batch0 := by
  apply History.verify_sound (p := prefix0p13u117) prefix0p13u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at117p0l13a12r548 : Cell 117 644 0 13 12 false 548 :=
  at117p0l13batch0Ok.1

theorem at117p0l13a14r3193 : Cell 117 644 0 13 14 false 3193 :=
  at117p0l13batch0Ok.2.1

theorem at117p0l13m11r332 : Cell 117 644 0 13 11 true 332 :=
  at117p0l13batch0Ok.2.2.1

theorem at117p0l13m24r4194236 : Cell 117 644 0 13 24 true 4194236 :=
  at117p0l13batch0Ok.2.2.2.1

theorem at117p0l13m11r142 : Cell 117 644 0 13 11 true 142 :=
  at117p0l13batch0Ok.2.2.2.2.1

theorem at117p0l13m7r30 : Cell 117 644 0 13 7 true 30 :=
  at117p0l13batch0Ok.2.2.2.2.2.1

theorem at117p0l13m12r433 : Cell 117 644 0 13 12 true 433 :=
  at117p0l13batch0Ok.2.2.2.2.2.2.1

theorem at117p0l13m10r141 : Cell 117 644 0 13 10 true 141 :=
  at117p0l13batch0Ok.2.2.2.2.2.2.2.1

theorem at117p0l13m24r4194237 : Cell 117 644 0 13 24 true 4194237 :=
  at117p0l13batch0Ok.2.2.2.2.2.2.2.2.1

theorem at117p0l13m11r139 : Cell 117 644 0 13 11 true 139 :=
  at117p0l13batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at117p0l13m24r4194235 : Cell 117 644 0 13 24 true 4194235 :=
  at117p0l13batch0Ok.2.2.2.2.2.2.2.2.2.2.1

private def at117p1l13batch0 : List Branch :=
  [⟨11, false, 548, [], 0x0c56⟩,
   ⟨13, false, 3193, [], 0x0d56⟩,
   ⟨10, true, 332, [], 0x0c560c560000⟩,
   ⟨23, true, 4194236, [], 0x0b61⟩,
   ⟨10, true, 142, [], 0x0c560c5a0000⟩,
   ⟨6, true, 30, [], 0x0c5a0d560d5a000000000b5900000b580b59000000000d5b0d5600000c5900000c580c5a000000000b590b590000000000000a590b590b58000000000a590b570b590000000000000000⟩,
   ⟨11, true, 433, [], 0x0d560d560000⟩,
   ⟨9, true, 141, [], 0x0c560c5600000b590000⟩,
   ⟨23, true, 4194237, [], 0x0b62⟩,
   ⟨10, true, 139, [], 0x0c560d560d5600000000⟩,
   ⟨23, true, 4194235, [], 0x0c61⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at117p1l13batch0Ok : proved 117 644 1 13 at117p1l13batch0 := by
  apply History.verify_sound (p := prefix1p13u117) prefix1p13u117Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem at117p1l13a12r548 : Cell 117 644 1 13 12 false 548 :=
  at117p1l13batch0Ok.1

theorem at117p1l13a14r3193 : Cell 117 644 1 13 14 false 3193 :=
  at117p1l13batch0Ok.2.1

theorem at117p1l13m11r332 : Cell 117 644 1 13 11 true 332 :=
  at117p1l13batch0Ok.2.2.1

theorem at117p1l13m24r4194236 : Cell 117 644 1 13 24 true 4194236 :=
  at117p1l13batch0Ok.2.2.2.1

theorem at117p1l13m11r142 : Cell 117 644 1 13 11 true 142 :=
  at117p1l13batch0Ok.2.2.2.2.1

theorem at117p1l13m7r30 : Cell 117 644 1 13 7 true 30 :=
  at117p1l13batch0Ok.2.2.2.2.2.1

theorem at117p1l13m12r433 : Cell 117 644 1 13 12 true 433 :=
  at117p1l13batch0Ok.2.2.2.2.2.2.1

theorem at117p1l13m10r141 : Cell 117 644 1 13 10 true 141 :=
  at117p1l13batch0Ok.2.2.2.2.2.2.2.1

theorem at117p1l13m24r4194237 : Cell 117 644 1 13 24 true 4194237 :=
  at117p1l13batch0Ok.2.2.2.2.2.2.2.2.1

theorem at117p1l13m11r139 : Cell 117 644 1 13 11 true 139 :=
  at117p1l13batch0Ok.2.2.2.2.2.2.2.2.2.1

theorem at117p1l13m24r4194235 : Cell 117 644 1 13 24 true 4194235 :=
  at117p1l13batch0Ok.2.2.2.2.2.2.2.2.2.2.1

end CollatzLocal.Narrow.TwinClaim
end
