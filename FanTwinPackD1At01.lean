module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t01 : Nat → Nat := twinRow% "p1s0t01.bin"

set_option profiler true in
public noncomputable def v11t01 : Nat → Nat := twinRow% "p1s1t01.bin"

set_option profiler true in
public noncomputable def v10t02 : Nat → Nat := twinRow% "p1s0t02.bin"

set_option profiler true in
public noncomputable def v11t02 : Nat → Nat := twinRow% "p1s1t02.bin"

private theorem first : v11t02 0 = v11t02 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
