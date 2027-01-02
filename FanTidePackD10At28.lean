module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t28 : Nat → Nat := tideRow% "p1s0t28.bin"

set_option profiler true in
public noncomputable def v10t29 : Nat → Nat := tideRow% "p1s0t29.bin"

set_option profiler true in
public noncomputable def v10t30 : Nat → Nat := tideRow% "p1s0t30.bin"

private theorem first : v10t30 0 = v10t30 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
