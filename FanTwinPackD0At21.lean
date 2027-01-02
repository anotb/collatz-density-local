module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v00t21 : Nat → Nat := twinRow% "p0s0t21.bin"

set_option profiler true in
public noncomputable def v01t21 : Nat → Nat := twinRow% "p0s1t21.bin"

set_option profiler true in
public noncomputable def v00t22 : Nat → Nat := twinRow% "p0s0t22.bin"

set_option profiler true in
public noncomputable def v01t22 : Nat → Nat := twinRow% "p0s1t22.bin"

private theorem first : v01t22 0 = v01t22 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
