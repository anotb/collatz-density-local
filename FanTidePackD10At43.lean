module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t43 : Nat → Nat := tideRow% "p1s0t43.bin"

set_option profiler true in
public noncomputable def v10t44 : Nat → Nat := tideRow% "p1s0t44.bin"

set_option profiler true in
public noncomputable def v10t45 : Nat → Nat := tideRow% "p1s0t45.bin"

private theorem first : v10t45 0 = v10t45 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
