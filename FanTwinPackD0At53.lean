module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v00t53 : Nat → Nat := twinRow% "p0s0t53.bin"

set_option profiler true in
public noncomputable def v01t53 : Nat → Nat := twinRow% "p0s1t53.bin"

set_option profiler true in
public noncomputable def v00t54 : Nat → Nat := twinRow% "p0s0t54.bin"

set_option profiler true in
public noncomputable def v01t54 : Nat → Nat := twinRow% "p0s1t54.bin"

private theorem first : v01t54 0 = v01t54 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
