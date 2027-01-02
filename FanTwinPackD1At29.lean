module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t29 : Nat → Nat := twinRow% "p1s0t29.bin"

set_option profiler true in
public noncomputable def v11t29 : Nat → Nat := twinRow% "p1s1t29.bin"

set_option profiler true in
public noncomputable def v10t30 : Nat → Nat := twinRow% "p1s0t30.bin"

set_option profiler true in
public noncomputable def v11t30 : Nat → Nat := twinRow% "p1s1t30.bin"

private theorem first : v11t30 0 = v11t30 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
