module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v00t59 : Nat → Nat := twinRow% "p0s0t59.bin"

set_option profiler true in
public noncomputable def v01t59 : Nat → Nat := twinRow% "p0s1t59.bin"

set_option profiler true in
public noncomputable def v00t60 : Nat → Nat := twinRow% "p0s0t60.bin"

set_option profiler true in
public noncomputable def v01t60 : Nat → Nat := twinRow% "p0s1t60.bin"

private theorem first : v01t60 0 = v01t60 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
