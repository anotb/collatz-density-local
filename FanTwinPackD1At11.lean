module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t11 : Nat → Nat := twinRow% "p1s0t11.bin"

set_option profiler true in
public noncomputable def v11t11 : Nat → Nat := twinRow% "p1s1t11.bin"

set_option profiler true in
public noncomputable def v10t12 : Nat → Nat := twinRow% "p1s0t12.bin"

set_option profiler true in
public noncomputable def v11t12 : Nat → Nat := twinRow% "p1s1t12.bin"

private theorem first : v11t12 0 = v11t12 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
