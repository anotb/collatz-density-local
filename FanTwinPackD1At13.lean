module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t13 : Nat → Nat := twinRow% "p1s0t13.bin"

set_option profiler true in
public noncomputable def v11t13 : Nat → Nat := twinRow% "p1s1t13.bin"

set_option profiler true in
public noncomputable def v10t14 : Nat → Nat := twinRow% "p1s0t14.bin"

set_option profiler true in
public noncomputable def v11t14 : Nat → Nat := twinRow% "p1s1t14.bin"

private theorem first : v11t14 0 = v11t14 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
