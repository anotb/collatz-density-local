module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v10t45 : Nat → Nat := twinRow% "p1s0t45.bin"

set_option profiler true in
public noncomputable def v11t45 : Nat → Nat := twinRow% "p1s1t45.bin"

set_option profiler true in
public noncomputable def v10t46 : Nat → Nat := twinRow% "p1s0t46.bin"

set_option profiler true in
public noncomputable def v11t46 : Nat → Nat := twinRow% "p1s1t46.bin"

private theorem first : v11t46 0 = v11t46 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
