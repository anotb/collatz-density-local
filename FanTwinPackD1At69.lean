module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t69 : Nat → Nat := twinRow% "p1s0t69.bin"

set_option profiler true in
public noncomputable def v11t69 : Nat → Nat := twinRow% "p1s1t69.bin"

set_option profiler true in
public noncomputable def v10t70 : Nat → Nat := twinRow% "p1s0t70.bin"

set_option profiler true in
public noncomputable def v11t70 : Nat → Nat := twinRow% "p1s1t70.bin"

private theorem first : v11t70 0 = v11t70 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
