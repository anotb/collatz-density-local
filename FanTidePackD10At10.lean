module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t10 : Nat → Nat := tideRow% "p1s0t10.bin"

set_option profiler true in
public noncomputable def v10t11 : Nat → Nat := tideRow% "p1s0t11.bin"

set_option profiler true in
public noncomputable def v10t12 : Nat → Nat := tideRow% "p1s0t12.bin"

private theorem first : v10t12 0 = v10t12 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
