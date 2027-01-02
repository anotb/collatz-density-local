module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t15 : Nat → Nat := twinRow% "p1s0t15.bin"

set_option profiler true in
public noncomputable def v11t15 : Nat → Nat := twinRow% "p1s1t15.bin"

set_option profiler true in
public noncomputable def v10t16 : Nat → Nat := twinRow% "p1s0t16.bin"

set_option profiler true in
public noncomputable def v11t16 : Nat → Nat := twinRow% "p1s1t16.bin"

private theorem first : v11t16 0 = v11t16 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
