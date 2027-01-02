module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t17 : Nat → Nat := twinRow% "p1s0t17.bin"

set_option profiler true in
public noncomputable def v11t17 : Nat → Nat := twinRow% "p1s1t17.bin"

set_option profiler true in
public noncomputable def v10t18 : Nat → Nat := twinRow% "p1s0t18.bin"

set_option profiler true in
public noncomputable def v11t18 : Nat → Nat := twinRow% "p1s1t18.bin"

private theorem first : v11t18 0 = v11t18 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
