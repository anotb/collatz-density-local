module
public import FanTideRankRows
public import FanPlaneRange
public import FanPlaneFastRead

/-! Proposed integer potential for the 250/251 rank moment. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Tide.RankCert
set_option maxHeartbeats 500000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 150000

def minus := table 251 0 251000000000 250000000000 998737035
def proposedMinus : ℕ → ℕ := fastPlane% "../Pulse/Rank/minus.bin"

theorem minus_lt (x : ℕ) : Plane.value .d14 proposedMinus x < 2147483648 :=
  Plane.value_lt ..

#print axioms minus_lt
end CollatzLocal.TritCube.Path.Fan.Tide.RankCert
end
