module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t07 : Nat → Nat := tideRow% "p1s0t07.bin"

set_option profiler true in
public noncomputable def v10t08 : Nat → Nat := tideRow% "p1s0t08.bin"

set_option profiler true in
public noncomputable def v10t09 : Nat → Nat := tideRow% "p1s0t09.bin"

private theorem first : v10t09 0 = v10t09 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
