module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t43 : Nat → Nat := twinRow% "p1s0t43.bin"

set_option profiler true in
public noncomputable def v11t43 : Nat → Nat := twinRow% "p1s1t43.bin"

set_option profiler true in
public noncomputable def v10t44 : Nat → Nat := twinRow% "p1s0t44.bin"

set_option profiler true in
public noncomputable def v11t44 : Nat → Nat := twinRow% "p1s1t44.bin"

private theorem first : v11t44 0 = v11t44 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
