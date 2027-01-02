module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t33 : Nat → Nat := twinRow% "p1s0t33.bin"

set_option profiler true in
public noncomputable def v11t33 : Nat → Nat := twinRow% "p1s1t33.bin"

set_option profiler true in
public noncomputable def v10t34 : Nat → Nat := twinRow% "p1s0t34.bin"

set_option profiler true in
public noncomputable def v11t34 : Nat → Nat := twinRow% "p1s1t34.bin"

private theorem first : v11t34 0 = v11t34 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
