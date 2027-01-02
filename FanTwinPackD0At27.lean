module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v00t27 : Nat → Nat := twinRow% "p0s0t27.bin"

set_option profiler true in
public noncomputable def v01t27 : Nat → Nat := twinRow% "p0s1t27.bin"

set_option profiler true in
public noncomputable def v00t28 : Nat → Nat := twinRow% "p0s0t28.bin"

set_option profiler true in
public noncomputable def v01t28 : Nat → Nat := twinRow% "p0s1t28.bin"

private theorem first : v01t28 0 = v01t28 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
