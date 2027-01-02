module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v00t41 : Nat → Nat := twinRow% "p0s0t41.bin"

set_option profiler true in
public noncomputable def v01t41 : Nat → Nat := twinRow% "p0s1t41.bin"

set_option profiler true in
public noncomputable def v00t42 : Nat → Nat := twinRow% "p0s0t42.bin"

set_option profiler true in
public noncomputable def v01t42 : Nat → Nat := twinRow% "p0s1t42.bin"

private theorem first : v01t42 0 = v01t42 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
