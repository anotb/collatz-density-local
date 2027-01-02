module
public import FanTideRankRows
public import FanPlaneRange
public import FanPlaneFastRead

/-! Proposed integer potential for the 329/320 rank moment. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Tide.RankCert
set_option maxHeartbeats 500000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 150000

def power := table 320 0 320000000000 329000000000 1009290063
def proposedPower : ℕ → ℕ := fastPlane% "../Pulse/Rank/power.bin"

theorem power_lt (x : ℕ) : Plane.value .d14 proposedPower x < 2147483648 :=
  Plane.value_lt ..

#print axioms power_lt
end CollatzLocal.TritCube.Path.Fan.Tide.RankCert
end
