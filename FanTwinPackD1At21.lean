module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t21 : Nat → Nat := twinRow% "p1s0t21.bin"

set_option profiler true in
public noncomputable def v11t21 : Nat → Nat := twinRow% "p1s1t21.bin"

set_option profiler true in
public noncomputable def v10t22 : Nat → Nat := twinRow% "p1s0t22.bin"

set_option profiler true in
public noncomputable def v11t22 : Nat → Nat := twinRow% "p1s1t22.bin"

private theorem first : v11t22 0 = v11t22 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
