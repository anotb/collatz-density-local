module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v00t15 : Nat → Nat := twinRow% "p0s0t15.bin"

set_option profiler true in
public noncomputable def v01t15 : Nat → Nat := twinRow% "p0s1t15.bin"

set_option profiler true in
public noncomputable def v00t16 : Nat → Nat := twinRow% "p0s0t16.bin"

set_option profiler true in
public noncomputable def v01t16 : Nat → Nat := twinRow% "p0s1t16.bin"

private theorem first : v01t16 0 = v01t16 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
