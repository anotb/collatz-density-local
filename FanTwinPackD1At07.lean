module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t07 : Nat → Nat := twinRow% "p1s0t07.bin"

set_option profiler true in
public noncomputable def v11t07 : Nat → Nat := twinRow% "p1s1t07.bin"

set_option profiler true in
public noncomputable def v10t08 : Nat → Nat := twinRow% "p1s0t08.bin"

set_option profiler true in
public noncomputable def v11t08 : Nat → Nat := twinRow% "p1s1t08.bin"

private theorem first : v11t08 0 = v11t08 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
