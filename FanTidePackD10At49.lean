module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t49 : Nat → Nat := tideRow% "p1s0t49.bin"

set_option profiler true in
public noncomputable def v10t50 : Nat → Nat := tideRow% "p1s0t50.bin"

set_option profiler true in
public noncomputable def v10t51 : Nat → Nat := tideRow% "p1s0t51.bin"

private theorem first : v10t51 0 = v10t51 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
