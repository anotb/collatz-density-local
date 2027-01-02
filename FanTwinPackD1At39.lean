module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t39 : Nat → Nat := twinRow% "p1s0t39.bin"

set_option profiler true in
public noncomputable def v11t39 : Nat → Nat := twinRow% "p1s1t39.bin"

set_option profiler true in
public noncomputable def v10t40 : Nat → Nat := twinRow% "p1s0t40.bin"

set_option profiler true in
public noncomputable def v11t40 : Nat → Nat := twinRow% "p1s1t40.bin"

private theorem first : v11t40 0 = v11t40 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
