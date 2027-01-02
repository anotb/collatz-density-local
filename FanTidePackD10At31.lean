module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t31 : Nat → Nat := tideRow% "p1s0t31.bin"

set_option profiler true in
public noncomputable def v10t32 : Nat → Nat := tideRow% "p1s0t32.bin"

set_option profiler true in
public noncomputable def v10t33 : Nat → Nat := tideRow% "p1s0t33.bin"

private theorem first : v10t33 0 = v10t33 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
