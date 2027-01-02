module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t57 : Nat → Nat := twinRow% "p1s0t57.bin"

set_option profiler true in
public noncomputable def v11t57 : Nat → Nat := twinRow% "p1s1t57.bin"

set_option profiler true in
public noncomputable def v10t58 : Nat → Nat := twinRow% "p1s0t58.bin"

set_option profiler true in
public noncomputable def v11t58 : Nat → Nat := twinRow% "p1s1t58.bin"

private theorem first : v11t58 0 = v11t58 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
