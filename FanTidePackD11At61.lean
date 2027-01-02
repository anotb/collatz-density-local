module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v11t61 : Nat → Nat := tideRow% "p1s1t61.bin"

set_option profiler true in
public noncomputable def v11t62 : Nat → Nat := tideRow% "p1s1t62.bin"

set_option profiler true in
public noncomputable def v11t63 : Nat → Nat := tideRow% "p1s1t63.bin"

private theorem first : v11t63 0 = v11t63 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
