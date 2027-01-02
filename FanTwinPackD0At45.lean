module
public meta import FanTwinPackRead

namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
set_option maxHeartbeats 320000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v00t45 : Nat → Nat := twinRow% "p0s0t45.bin"

set_option profiler true in
public noncomputable def v01t45 : Nat → Nat := twinRow% "p0s1t45.bin"

set_option profiler true in
public noncomputable def v00t46 : Nat → Nat := twinRow% "p0s0t46.bin"

set_option profiler true in
public noncomputable def v01t46 : Nat → Nat := twinRow% "p0s1t46.bin"

private theorem first : v01t46 0 = v01t46 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
