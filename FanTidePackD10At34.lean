module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t34 : Nat → Nat := tideRow% "p1s0t34.bin"

set_option profiler true in
public noncomputable def v10t35 : Nat → Nat := tideRow% "p1s0t35.bin"

set_option profiler true in
public noncomputable def v10t36 : Nat → Nat := tideRow% "p1s0t36.bin"

private theorem first : v10t36 0 = v10t36 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
