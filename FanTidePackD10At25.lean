module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t25 : Nat → Nat := tideRow% "p1s0t25.bin"

set_option profiler true in
public noncomputable def v10t26 : Nat → Nat := tideRow% "p1s0t26.bin"

set_option profiler true in
public noncomputable def v10t27 : Nat → Nat := tideRow% "p1s0t27.bin"

private theorem first : v10t27 0 = v10t27 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
