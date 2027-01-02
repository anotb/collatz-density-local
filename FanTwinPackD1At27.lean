module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t27 : Nat → Nat := twinRow% "p1s0t27.bin"

set_option profiler true in
public noncomputable def v11t27 : Nat → Nat := twinRow% "p1s1t27.bin"

set_option profiler true in
public noncomputable def v10t28 : Nat → Nat := twinRow% "p1s0t28.bin"

set_option profiler true in
public noncomputable def v11t28 : Nat → Nat := twinRow% "p1s1t28.bin"

private theorem first : v11t28 0 = v11t28 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
