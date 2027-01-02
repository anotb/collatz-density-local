module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v00t33 : Nat → Nat := twinRow% "p0s0t33.bin"

set_option profiler true in
public noncomputable def v01t33 : Nat → Nat := twinRow% "p0s1t33.bin"

set_option profiler true in
public noncomputable def v00t34 : Nat → Nat := twinRow% "p0s0t34.bin"

set_option profiler true in
public noncomputable def v01t34 : Nat → Nat := twinRow% "p0s1t34.bin"

private theorem first : v01t34 0 = v01t34 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
