module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t37 : Nat → Nat := twinRow% "p1s0t37.bin"

set_option profiler true in
public noncomputable def v11t37 : Nat → Nat := twinRow% "p1s1t37.bin"

set_option profiler true in
public noncomputable def v10t38 : Nat → Nat := twinRow% "p1s0t38.bin"

set_option profiler true in
public noncomputable def v11t38 : Nat → Nat := twinRow% "p1s1t38.bin"

private theorem first : v11t38 0 = v11t38 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
