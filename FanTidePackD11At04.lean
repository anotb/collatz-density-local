module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v11t04 : Nat → Nat := tideRow% "p1s1t04.bin"

set_option profiler true in
public noncomputable def v11t05 : Nat → Nat := tideRow% "p1s1t05.bin"

set_option profiler true in
public noncomputable def v11t06 : Nat → Nat := tideRow% "p1s1t06.bin"

private theorem first : v11t06 0 = v11t06 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
