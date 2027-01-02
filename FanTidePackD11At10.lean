module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v11t10 : Nat → Nat := tideRow% "p1s1t10.bin"

set_option profiler true in
public noncomputable def v11t11 : Nat → Nat := tideRow% "p1s1t11.bin"

set_option profiler true in
public noncomputable def v11t12 : Nat → Nat := tideRow% "p1s1t12.bin"

private theorem first : v11t12 0 = v11t12 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
