module

public import Level.Count.Estimate.TwinClaimGroup

/-! # The unmarked estimate at binary skip 69 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at69p2l9batch0 : List Branch :=
  [⟨2, false, 0, [], 0x373535000035363500003600003535353500000035360000353700353500350000000035360035360000353735000036000035360036003536003600000000⟩,
   ⟨2, false, 1, [], 0x363535000035360036000035353500003536000035373500003700000035370035360000353835003500003735000000353700353700003537003600000000⟩,
   ⟨2, true, 0, [], 0x35360035370000373835003700003535000000353536000035370000353935350000350035003500003635000000003537003536000035383500350000353500350000003537003736000035373600003835003500350000000000⟩,
   ⟨2, true, 1, [], 0x3535350000353600003536370000360000353537000035360000353a37003500350035003500350000363500000000353535000035360000373835003500003600003537003536000035373500003700000000⟩]

set_option maxHeartbeats 22000000 in
private theorem at69p2l9batch0Ok : proved 69 644 2 9 at69p2l9batch0 := by
  apply verify_sound (p := (warm 2 9 69)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at69p2l9a3r0 : Cell 69 644 2 9 3 false 0 :=
  at69p2l9batch0Ok.1

theorem at69p2l9a3r1 : Cell 69 644 2 9 3 false 1 :=
  at69p2l9batch0Ok.2.1

theorem at69p2l9m3r0 : Cell 69 644 2 9 3 true 0 :=
  at69p2l9batch0Ok.2.2.1

theorem at69p2l9m3r1 : Cell 69 644 2 9 3 true 1 :=
  at69p2l9batch0Ok.2.2.2.1

theorem at69p2l9 : Sector 69 644 2 9 :=
  roots at69p2l9a3r0 at69p2l9a3r1 at69p2l9m3r0 at69p2l9m3r1

private def at69p3l9batch0 : List Branch :=
  [⟨2, false, 0, [], 0x35353500003537003500003636003536003500000036353500003537350000350000363500363500000000⟩,
   ⟨2, false, 1, [], 0x353500363500003636003537003500000036353500003537003500003635350000363700000000⟩,
   ⟨2, true, 0, [], 0x373600353735000035000035370036003537350000353500000000363600353935003500350000360000353535000036003537003600000000⟩,
   ⟨2, true, 1, [], 0x3635350000353535000035000035360036003538350035000037000000363600353735000035350000003536003600353835003500003600000000⟩]

set_option maxHeartbeats 22000000 in
private theorem at69p3l9batch0Ok : proved 69 644 3 9 at69p3l9batch0 := by
  apply verify_sound (p := (warm 3 9 69)) rfl
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩

theorem at69p3l9a3r0 : Cell 69 644 3 9 3 false 0 :=
  at69p3l9batch0Ok.1

theorem at69p3l9a3r1 : Cell 69 644 3 9 3 false 1 :=
  at69p3l9batch0Ok.2.1

theorem at69p3l9m3r0 : Cell 69 644 3 9 3 true 0 :=
  at69p3l9batch0Ok.2.2.1

theorem at69p3l9m3r1 : Cell 69 644 3 9 3 true 1 :=
  at69p3l9batch0Ok.2.2.2.1

theorem at69p3l9 : Sector 69 644 3 9 :=
  roots at69p3l9a3r0 at69p3l9a3r1 at69p3l9m3r0 at69p3l9m3r1

private def at69p8l10batch0 : List Branch :=
  [⟨17, true, 65492, [], 0x3f38003e00⟩]

set_option maxHeartbeats 22000000 in
private theorem at69p8l10batch0Ok : proved 69 644 8 10 at69p8l10batch0 := by
  apply verify_sound (p := (warm 8 10 69)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at69p8l10m18r65492 : Cell 69 644 8 10 18 true 65492 :=
  at69p8l10batch0Ok.1

private def at69p9l10batch0 : List Branch :=
  [⟨17, true, 65492, [], 0x3d⟩]

set_option maxHeartbeats 22000000 in
private theorem at69p9l10batch0Ok : proved 69 644 9 10 at69p9l10batch0 := by
  apply verify_sound (p := (warm 9 10 69)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at69p9l10m18r65492 : Cell 69 644 9 10 18 true 65492 :=
  at69p9l10batch0Ok.1

private def at69p5l9batch0 : List Branch :=
  [⟨17, true, 65492, [], 0x3c⟩]

set_option maxHeartbeats 22000000 in
private theorem at69p5l9batch0Ok : proved 69 644 5 9 at69p5l9batch0 := by
  apply verify_sound (p := (warm 5 9 69)) rfl
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at69p5l9m18r65492 : Cell 69 644 5 9 18 true 65492 :=
  at69p5l9batch0Ok.1

end CollatzLocal.Narrow.TwinClaim
end
