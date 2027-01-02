module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t25 : Nat → Nat := twinRow% "p1s0t25.bin"

set_option profiler true in
public noncomputable def v11t25 : Nat → Nat := twinRow% "p1s1t25.bin"

set_option profiler true in
public noncomputable def v10t26 : Nat → Nat := twinRow% "p1s0t26.bin"

set_option profiler true in
public noncomputable def v11t26 : Nat → Nat := twinRow% "p1s1t26.bin"

private theorem first : v11t26 0 = v11t26 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
