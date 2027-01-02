module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v20t15 : Nat → Nat := tideRow% "p2s0t15.bin"

set_option profiler true in
public noncomputable def v20t16 : Nat → Nat := tideRow% "p2s0t16.bin"

set_option profiler true in
public noncomputable def v20t17 : Nat → Nat := tideRow% "p2s0t17.bin"

set_option profiler true in
public noncomputable def v20t18 : Nat → Nat := tideRow% "p2s0t18.bin"

set_option profiler true in
public noncomputable def v20t19 : Nat → Nat := tideRow% "p2s0t19.bin"

set_option profiler true in
public noncomputable def v20t20 : Nat → Nat := tideRow% "p2s0t20.bin"

set_option profiler true in
public noncomputable def v20t21 : Nat → Nat := tideRow% "p2s0t21.bin"

set_option profiler true in
public noncomputable def v20t22 : Nat → Nat := tideRow% "p2s0t22.bin"

set_option profiler true in
public noncomputable def v20t23 : Nat → Nat := tideRow% "p2s0t23.bin"

set_option profiler true in
public noncomputable def v20t24 : Nat → Nat := tideRow% "p2s0t24.bin"

set_option profiler true in
public noncomputable def v20t25 : Nat → Nat := tideRow% "p2s0t25.bin"

set_option profiler true in
public noncomputable def v20t26 : Nat → Nat := tideRow% "p2s0t26.bin"

private theorem first : v20t26 0 = v20t26 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
