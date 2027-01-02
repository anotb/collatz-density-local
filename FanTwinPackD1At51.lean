module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t51 : Nat → Nat := twinRow% "p1s0t51.bin"

set_option profiler true in
public noncomputable def v11t51 : Nat → Nat := twinRow% "p1s1t51.bin"

set_option profiler true in
public noncomputable def v10t52 : Nat → Nat := twinRow% "p1s0t52.bin"

set_option profiler true in
public noncomputable def v11t52 : Nat → Nat := twinRow% "p1s1t52.bin"

private theorem first : v11t52 0 = v11t52 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
