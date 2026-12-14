module

public import Level.Count.Estimate.TwinClaimShare

/-! # The unmarked estimate at binary skip 61 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

set_option maxHeartbeats 16000000 in
theorem at61p4l6 : Sector 61 644 4 6 := by
  apply four_sound (p := warm 4 6 61) (f := 40)
    (a := 0x2e2f002f002d332f0032002d002d003000002d002f2f0000002f30002e2f00002d312d0031002d00002f002f2e00000000)
    (b := 0x2f2e2f00002f2d002e2f0000002f2f2d00002d302d00002f002f302d0000000000)
    (c := 0x2f302e00002f002f3000002d312d003000002f002d2e002f00000030302f00002f002e2f00002d30002e3000002f2f300000000000)
    (d := 0x2f302e00002f2f00002d30002f002d2e002f0000002f302e00002f002e2f000030303000002f002e2f002f30002d0000000000) rfl
  decide +kernel

set_option maxHeartbeats 16000000 in
theorem at61p5l6 : Sector 61 644 5 6 := by
  apply four_sound (p := warm 5 6 61) (f := 40)
    (a := 0x2e2f2e00002e2d002e2f000000)
    (b := 0x2e2e2d00002e2f2e000000)
    (c := 0x2e2e002f2d002f00002f2d002f2e2f00000000)
    (d := 0x2f2e002e2d002e00002f2e002f2e002f000000) rfl
  decide +kernel

end CollatzLocal.Narrow.TwinClaim
end
