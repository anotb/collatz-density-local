module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v00t55 : Nat → Nat := twinRow% "p0s0t55.bin"

set_option profiler true in
public noncomputable def v01t55 : Nat → Nat := twinRow% "p0s1t55.bin"

set_option profiler true in
public noncomputable def v00t56 : Nat → Nat := twinRow% "p0s0t56.bin"

set_option profiler true in
public noncomputable def v01t56 : Nat → Nat := twinRow% "p0s1t56.bin"

private theorem first : v01t56 0 = v01t56 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
