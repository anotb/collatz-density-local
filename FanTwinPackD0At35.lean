module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v00t35 : Nat → Nat := twinRow% "p0s0t35.bin"

set_option profiler true in
public noncomputable def v01t35 : Nat → Nat := twinRow% "p0s1t35.bin"

set_option profiler true in
public noncomputable def v00t36 : Nat → Nat := twinRow% "p0s0t36.bin"

set_option profiler true in
public noncomputable def v01t36 : Nat → Nat := twinRow% "p0s1t36.bin"

private theorem first : v01t36 0 = v01t36 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
