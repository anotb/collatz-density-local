module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t46 : Nat → Nat := tideRow% "p1s0t46.bin"

set_option profiler true in
public noncomputable def v10t47 : Nat → Nat := tideRow% "p1s0t47.bin"

set_option profiler true in
public noncomputable def v10t48 : Nat → Nat := tideRow% "p1s0t48.bin"

private theorem first : v10t48 0 = v10t48 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
