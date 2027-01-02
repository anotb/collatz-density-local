module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v00t65 : Nat → Nat := twinRow% "p0s0t65.bin"

set_option profiler true in
public noncomputable def v01t65 : Nat → Nat := twinRow% "p0s1t65.bin"

set_option profiler true in
public noncomputable def v00t66 : Nat → Nat := twinRow% "p0s0t66.bin"

set_option profiler true in
public noncomputable def v01t66 : Nat → Nat := twinRow% "p0s1t66.bin"

private theorem first : v01t66 0 = v01t66 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
