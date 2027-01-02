module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v00t05 : Nat → Nat := twinRow% "p0s0t05.bin"

set_option profiler true in
public noncomputable def v01t05 : Nat → Nat := twinRow% "p0s1t05.bin"

set_option profiler true in
public noncomputable def v00t06 : Nat → Nat := twinRow% "p0s0t06.bin"

set_option profiler true in
public noncomputable def v01t06 : Nat → Nat := twinRow% "p0s1t06.bin"

private theorem first : v01t06 0 = v01t06 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
