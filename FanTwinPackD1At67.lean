module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t67 : Nat → Nat := twinRow% "p1s0t67.bin"

set_option profiler true in
public noncomputable def v11t67 : Nat → Nat := twinRow% "p1s1t67.bin"

set_option profiler true in
public noncomputable def v10t68 : Nat → Nat := twinRow% "p1s0t68.bin"

set_option profiler true in
public noncomputable def v11t68 : Nat → Nat := twinRow% "p1s1t68.bin"

private theorem first : v11t68 0 = v11t68 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
