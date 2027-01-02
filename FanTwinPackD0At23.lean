module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v00t23 : Nat → Nat := twinRow% "p0s0t23.bin"

set_option profiler true in
public noncomputable def v01t23 : Nat → Nat := twinRow% "p0s1t23.bin"

set_option profiler true in
public noncomputable def v00t24 : Nat → Nat := twinRow% "p0s0t24.bin"

set_option profiler true in
public noncomputable def v01t24 : Nat → Nat := twinRow% "p0s1t24.bin"

private theorem first : v01t24 0 = v01t24 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
