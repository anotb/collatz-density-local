module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t03 : Nat → Nat := twinRow% "p1s0t03.bin"

set_option profiler true in
public noncomputable def v11t03 : Nat → Nat := twinRow% "p1s1t03.bin"

set_option profiler true in
public noncomputable def v10t04 : Nat → Nat := twinRow% "p1s0t04.bin"

set_option profiler true in
public noncomputable def v11t04 : Nat → Nat := twinRow% "p1s1t04.bin"

private theorem first : v11t04 0 = v11t04 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
