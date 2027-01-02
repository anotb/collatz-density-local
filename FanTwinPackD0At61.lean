module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v00t61 : Nat → Nat := twinRow% "p0s0t61.bin"

set_option profiler true in
public noncomputable def v01t61 : Nat → Nat := twinRow% "p0s1t61.bin"

set_option profiler true in
public noncomputable def v00t62 : Nat → Nat := twinRow% "p0s0t62.bin"

set_option profiler true in
public noncomputable def v01t62 : Nat → Nat := twinRow% "p0s1t62.bin"

private theorem first : v01t62 0 = v01t62 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
