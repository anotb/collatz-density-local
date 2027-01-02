module
public import FanTideRankRows
public import FanPlaneRange
public import FanPlaneFastRead

/-! Proposed integer potential for the 251/250 rank moment. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Tide.RankCert
set_option maxHeartbeats 500000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 150000

def plus := table 250 0 250000000000 251000000000 1001313892
def proposedPlus : ℕ → ℕ := fastPlane% "../Pulse/Rank/plus.bin"

theorem plus_lt (x : ℕ) : Plane.value .d14 proposedPlus x < 2147483648 :=
  Plane.value_lt ..

#print axioms plus_lt
end CollatzLocal.TritCube.Path.Fan.Tide.RankCert
end
