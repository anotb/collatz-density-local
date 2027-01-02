module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t35 : Nat → Nat := twinRow% "p1s0t35.bin"

set_option profiler true in
public noncomputable def v11t35 : Nat → Nat := twinRow% "p1s1t35.bin"

set_option profiler true in
public noncomputable def v10t36 : Nat → Nat := twinRow% "p1s0t36.bin"

set_option profiler true in
public noncomputable def v11t36 : Nat → Nat := twinRow% "p1s1t36.bin"

private theorem first : v11t36 0 = v11t36 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
