module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v00t57 : Nat → Nat := twinRow% "p0s0t57.bin"

set_option profiler true in
public noncomputable def v01t57 : Nat → Nat := twinRow% "p0s1t57.bin"

set_option profiler true in
public noncomputable def v00t58 : Nat → Nat := twinRow% "p0s0t58.bin"

set_option profiler true in
public noncomputable def v01t58 : Nat → Nat := twinRow% "p0s1t58.bin"

private theorem first : v01t58 0 = v01t58 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
