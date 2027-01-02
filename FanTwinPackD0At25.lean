module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v00t25 : Nat → Nat := twinRow% "p0s0t25.bin"

set_option profiler true in
public noncomputable def v01t25 : Nat → Nat := twinRow% "p0s1t25.bin"

set_option profiler true in
public noncomputable def v00t26 : Nat → Nat := twinRow% "p0s0t26.bin"

set_option profiler true in
public noncomputable def v01t26 : Nat → Nat := twinRow% "p0s1t26.bin"

private theorem first : v01t26 0 = v01t26 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
