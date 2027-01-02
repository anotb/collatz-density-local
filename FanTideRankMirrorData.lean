module
public import FanTideRankRows
public import FanPlaneRange
public import FanPlaneFastRead

/-! Proposed integer potential for the 320/329 rank moment. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Tide.RankCert
set_option maxHeartbeats 500000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 150000

def mirror := table 329 0 329000000000 320000000000 991315723
def proposedMirror : ℕ → ℕ := fastPlane% "../Pulse/Rank/mirror.bin"

theorem mirror_lt (x : ℕ) : Plane.value .d14 proposedMirror x < 2147483648 :=
  Plane.value_lt ..

#print axioms mirror_lt
end CollatzLocal.TritCube.Path.Fan.Tide.RankCert
end
