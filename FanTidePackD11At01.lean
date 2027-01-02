module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v11t01 : Nat → Nat := tideRow% "p1s1t01.bin"

set_option profiler true in
public noncomputable def v11t02 : Nat → Nat := tideRow% "p1s1t02.bin"

set_option profiler true in
public noncomputable def v11t03 : Nat → Nat := tideRow% "p1s1t03.bin"

private theorem first : v11t03 0 = v11t03 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
