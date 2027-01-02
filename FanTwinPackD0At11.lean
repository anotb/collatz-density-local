module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v00t11 : Nat → Nat := twinRow% "p0s0t11.bin"

set_option profiler true in
public noncomputable def v01t11 : Nat → Nat := twinRow% "p0s1t11.bin"

set_option profiler true in
public noncomputable def v00t12 : Nat → Nat := twinRow% "p0s0t12.bin"

set_option profiler true in
public noncomputable def v01t12 : Nat → Nat := twinRow% "p0s1t12.bin"

private theorem first : v01t12 0 = v01t12 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
