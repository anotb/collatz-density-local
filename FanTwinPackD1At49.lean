module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t49 : Nat → Nat := twinRow% "p1s0t49.bin"

set_option profiler true in
public noncomputable def v11t49 : Nat → Nat := twinRow% "p1s1t49.bin"

set_option profiler true in
public noncomputable def v10t50 : Nat → Nat := twinRow% "p1s0t50.bin"

set_option profiler true in
public noncomputable def v11t50 : Nat → Nat := twinRow% "p1s1t50.bin"

private theorem first : v11t50 0 = v11t50 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
