module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v00t19 : Nat → Nat := twinRow% "p0s0t19.bin"

set_option profiler true in
public noncomputable def v01t19 : Nat → Nat := twinRow% "p0s1t19.bin"

set_option profiler true in
public noncomputable def v00t20 : Nat → Nat := twinRow% "p0s0t20.bin"

set_option profiler true in
public noncomputable def v01t20 : Nat → Nat := twinRow% "p0s1t20.bin"

private theorem first : v01t20 0 = v01t20 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
