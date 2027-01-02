module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v00t07 : Nat → Nat := twinRow% "p0s0t07.bin"

set_option profiler true in
public noncomputable def v01t07 : Nat → Nat := twinRow% "p0s1t07.bin"

set_option profiler true in
public noncomputable def v00t08 : Nat → Nat := twinRow% "p0s0t08.bin"

set_option profiler true in
public noncomputable def v01t08 : Nat → Nat := twinRow% "p0s1t08.bin"

private theorem first : v01t08 0 = v01t08 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
