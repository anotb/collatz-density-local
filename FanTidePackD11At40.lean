module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v11t40 : Nat → Nat := tideRow% "p1s1t40.bin"

set_option profiler true in
public noncomputable def v11t41 : Nat → Nat := tideRow% "p1s1t41.bin"

set_option profiler true in
public noncomputable def v11t42 : Nat → Nat := tideRow% "p1s1t42.bin"

private theorem first : v11t42 0 = v11t42 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
