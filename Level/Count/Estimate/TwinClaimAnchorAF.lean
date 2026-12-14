module

public import Level.Count.Estimate.TwinClaimShare

/-! # The unmarked estimate at binary skip 61 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

set_option maxHeartbeats 16000000 in
theorem at61p5l7 : Sector 61 644 5 7 := by
  apply four_sound (p := warm 5 7 61) (f := 40)
    (a := 0x2e2e00302e00002e2e002e002e30002e002f000000)
    (b := 0x2e2e002f002e2e002e00002f2f2f000000)
    (c := 0x2f2f002e312e00002e002f00002e322e002e00002e002f002e30002e002e2f00000000)
    (d := 0x2f2e002f2e0000302e002f00002f2e2e0000302e0030000000) rfl
  decide +kernel

set_option maxHeartbeats 16000000 in
theorem at61p6l7 : Sector 61 644 6 7 := by
  apply four_sound (p := warm 6 7 61) (f := 40)
    (a := 0x2e2e2e00002f2e2e000000)
    (b := 0x2e2e002f002e2e2e000000)
    (c := 0x2e2e002f2e00002f2e00302e002e2e00000000)
    (d := 0x2f2f002f2e00002e2e002e002f2e002f000000) rfl
  decide +kernel

set_option maxHeartbeats 16000000 in
theorem at61p7l7 : Sector 61 644 7 7 := by
  apply four_sound (p := warm 7 7 61) (f := 40)
    (a := 0x2e2e2e00002e2f0000)
    (b := 0x2e2e002e2f0000)
    (c := 0x2f302e00002e2e002e2e002e000000)
    (d := 0x2e2e002e2e00002f2f2e000000) rfl
  decide +kernel

end CollatzLocal.Narrow.TwinClaim
end
