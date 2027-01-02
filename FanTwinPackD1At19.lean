module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t19 : Nat → Nat := twinRow% "p1s0t19.bin"

set_option profiler true in
public noncomputable def v11t19 : Nat → Nat := twinRow% "p1s1t19.bin"

set_option profiler true in
public noncomputable def v10t20 : Nat → Nat := twinRow% "p1s0t20.bin"

set_option profiler true in
public noncomputable def v11t20 : Nat → Nat := twinRow% "p1s1t20.bin"

private theorem first : v11t20 0 = v11t20 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
