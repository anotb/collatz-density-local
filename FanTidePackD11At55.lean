module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v11t55 : Nat → Nat := tideRow% "p1s1t55.bin"

set_option profiler true in
public noncomputable def v11t56 : Nat → Nat := tideRow% "p1s1t56.bin"

set_option profiler true in
public noncomputable def v11t57 : Nat → Nat := tideRow% "p1s1t57.bin"

private theorem first : v11t57 0 = v11t57 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
