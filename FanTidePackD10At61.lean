module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t61 : Nat → Nat := tideRow% "p1s0t61.bin"

set_option profiler true in
public noncomputable def v10t62 : Nat → Nat := tideRow% "p1s0t62.bin"

set_option profiler true in
public noncomputable def v10t63 : Nat → Nat := tideRow% "p1s0t63.bin"

private theorem first : v10t63 0 = v10t63 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
