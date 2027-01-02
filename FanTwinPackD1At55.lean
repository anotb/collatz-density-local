module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t55 : Nat → Nat := twinRow% "p1s0t55.bin"

set_option profiler true in
public noncomputable def v11t55 : Nat → Nat := twinRow% "p1s1t55.bin"

set_option profiler true in
public noncomputable def v10t56 : Nat → Nat := twinRow% "p1s0t56.bin"

set_option profiler true in
public noncomputable def v11t56 : Nat → Nat := twinRow% "p1s1t56.bin"

private theorem first : v11t56 0 = v11t56 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
