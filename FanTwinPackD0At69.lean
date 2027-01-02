module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v00t69 : Nat → Nat := twinRow% "p0s0t69.bin"

set_option profiler true in
public noncomputable def v01t69 : Nat → Nat := twinRow% "p0s1t69.bin"

set_option profiler true in
public noncomputable def v00t70 : Nat → Nat := twinRow% "p0s0t70.bin"

set_option profiler true in
public noncomputable def v01t70 : Nat → Nat := twinRow% "p0s1t70.bin"

private theorem first : v01t70 0 = v01t70 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
