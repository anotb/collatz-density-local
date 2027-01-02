module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t40 : Nat → Nat := tideRow% "p1s0t40.bin"

set_option profiler true in
public noncomputable def v10t41 : Nat → Nat := tideRow% "p1s0t41.bin"

set_option profiler true in
public noncomputable def v10t42 : Nat → Nat := tideRow% "p1s0t42.bin"

private theorem first : v10t42 0 = v10t42 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
