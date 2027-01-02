module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v11t37 : Nat → Nat := tideRow% "p1s1t37.bin"

set_option profiler true in
public noncomputable def v11t38 : Nat → Nat := tideRow% "p1s1t38.bin"

set_option profiler true in
public noncomputable def v11t39 : Nat → Nat := tideRow% "p1s1t39.bin"

private theorem first : v11t39 0 = v11t39 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
