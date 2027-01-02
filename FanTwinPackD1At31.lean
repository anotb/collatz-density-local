module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t31 : Nat → Nat := twinRow% "p1s0t31.bin"

set_option profiler true in
public noncomputable def v11t31 : Nat → Nat := twinRow% "p1s1t31.bin"

set_option profiler true in
public noncomputable def v10t32 : Nat → Nat := twinRow% "p1s0t32.bin"

set_option profiler true in
public noncomputable def v11t32 : Nat → Nat := twinRow% "p1s1t32.bin"

private theorem first : v11t32 0 = v11t32 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
