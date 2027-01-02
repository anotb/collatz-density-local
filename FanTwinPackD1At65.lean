module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t65 : Nat → Nat := twinRow% "p1s0t65.bin"

set_option profiler true in
public noncomputable def v11t65 : Nat → Nat := twinRow% "p1s1t65.bin"

set_option profiler true in
public noncomputable def v10t66 : Nat → Nat := twinRow% "p1s0t66.bin"

set_option profiler true in
public noncomputable def v11t66 : Nat → Nat := twinRow% "p1s1t66.bin"

private theorem first : v11t66 0 = v11t66 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
