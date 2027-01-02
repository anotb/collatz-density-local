module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t09 : Nat → Nat := twinRow% "p1s0t09.bin"

set_option profiler true in
public noncomputable def v11t09 : Nat → Nat := twinRow% "p1s1t09.bin"

set_option profiler true in
public noncomputable def v10t10 : Nat → Nat := twinRow% "p1s0t10.bin"

set_option profiler true in
public noncomputable def v11t10 : Nat → Nat := twinRow% "p1s1t10.bin"

private theorem first : v11t10 0 = v11t10 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
