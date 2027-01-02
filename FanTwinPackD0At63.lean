module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v00t63 : Nat → Nat := twinRow% "p0s0t63.bin"

set_option profiler true in
public noncomputable def v01t63 : Nat → Nat := twinRow% "p0s1t63.bin"

set_option profiler true in
public noncomputable def v00t64 : Nat → Nat := twinRow% "p0s0t64.bin"

set_option profiler true in
public noncomputable def v01t64 : Nat → Nat := twinRow% "p0s1t64.bin"

private theorem first : v01t64 0 = v01t64 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
