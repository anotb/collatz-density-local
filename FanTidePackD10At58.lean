module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t58 : Nat → Nat := tideRow% "p1s0t58.bin"

set_option profiler true in
public noncomputable def v10t59 : Nat → Nat := tideRow% "p1s0t59.bin"

set_option profiler true in
public noncomputable def v10t60 : Nat → Nat := tideRow% "p1s0t60.bin"

private theorem first : v10t60 0 = v10t60 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
