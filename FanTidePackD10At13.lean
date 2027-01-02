module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t13 : Nat → Nat := tideRow% "p1s0t13.bin"

set_option profiler true in
public noncomputable def v10t14 : Nat → Nat := tideRow% "p1s0t14.bin"

set_option profiler true in
public noncomputable def v10t15 : Nat → Nat := tideRow% "p1s0t15.bin"

private theorem first : v10t15 0 = v10t15 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
