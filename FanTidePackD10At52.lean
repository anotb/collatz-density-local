module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t52 : Nat → Nat := tideRow% "p1s0t52.bin"

set_option profiler true in
public noncomputable def v10t53 : Nat → Nat := tideRow% "p1s0t53.bin"

set_option profiler true in
public noncomputable def v10t54 : Nat → Nat := tideRow% "p1s0t54.bin"

private theorem first : v10t54 0 = v10t54 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
