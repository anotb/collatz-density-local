module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t64 : Nat → Nat := tideRow% "p1s0t64.bin"

set_option profiler true in
public noncomputable def v10t65 : Nat → Nat := tideRow% "p1s0t65.bin"

set_option profiler true in
public noncomputable def v10t66 : Nat → Nat := tideRow% "p1s0t66.bin"

private theorem first : v10t66 0 = v10t66 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
