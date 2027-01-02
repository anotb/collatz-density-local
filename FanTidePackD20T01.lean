module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v20t01 : Nat → Nat := tideRow% "p2s0t01.bin"

private theorem first : v20t01 0 = v20t01 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
