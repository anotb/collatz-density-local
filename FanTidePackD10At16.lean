module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t16 : Nat → Nat := tideRow% "p1s0t16.bin"

set_option profiler true in
public noncomputable def v10t17 : Nat → Nat := tideRow% "p1s0t17.bin"

set_option profiler true in
public noncomputable def v10t18 : Nat → Nat := tideRow% "p1s0t18.bin"

private theorem first : v10t18 0 = v10t18 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
