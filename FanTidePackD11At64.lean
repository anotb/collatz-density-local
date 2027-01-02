module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v11t64 : Nat → Nat := tideRow% "p1s1t64.bin"

set_option profiler true in
public noncomputable def v11t65 : Nat → Nat := tideRow% "p1s1t65.bin"

set_option profiler true in
public noncomputable def v11t66 : Nat → Nat := tideRow% "p1s1t66.bin"

private theorem first : v11t66 0 = v11t66 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
