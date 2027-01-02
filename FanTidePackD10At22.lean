module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t22 : Nat → Nat := tideRow% "p1s0t22.bin"

set_option profiler true in
public noncomputable def v10t23 : Nat → Nat := tideRow% "p1s0t23.bin"

set_option profiler true in
public noncomputable def v10t24 : Nat → Nat := tideRow% "p1s0t24.bin"

private theorem first : v10t24 0 = v10t24 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
