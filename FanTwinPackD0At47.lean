module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v00t47 : Nat → Nat := twinRow% "p0s0t47.bin"

set_option profiler true in
public noncomputable def v01t47 : Nat → Nat := twinRow% "p0s1t47.bin"

set_option profiler true in
public noncomputable def v00t48 : Nat → Nat := twinRow% "p0s0t48.bin"

set_option profiler true in
public noncomputable def v01t48 : Nat → Nat := twinRow% "p0s1t48.bin"

private theorem first : v01t48 0 = v01t48 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
