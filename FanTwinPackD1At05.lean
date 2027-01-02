module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t05 : Nat → Nat := twinRow% "p1s0t05.bin"

set_option profiler true in
public noncomputable def v11t05 : Nat → Nat := twinRow% "p1s1t05.bin"

set_option profiler true in
public noncomputable def v10t06 : Nat → Nat := twinRow% "p1s0t06.bin"

set_option profiler true in
public noncomputable def v11t06 : Nat → Nat := twinRow% "p1s1t06.bin"

private theorem first : v11t06 0 = v11t06 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
