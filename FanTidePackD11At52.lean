module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v11t52 : Nat → Nat := tideRow% "p1s1t52.bin"

set_option profiler true in
public noncomputable def v11t53 : Nat → Nat := tideRow% "p1s1t53.bin"

set_option profiler true in
public noncomputable def v11t54 : Nat → Nat := tideRow% "p1s1t54.bin"

private theorem first : v11t54 0 = v11t54 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
