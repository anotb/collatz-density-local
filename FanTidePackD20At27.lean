module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v20t27 : Nat → Nat := tideRow% "p2s0t27.bin"

set_option profiler true in
public noncomputable def v20t28 : Nat → Nat := tideRow% "p2s0t28.bin"

set_option profiler true in
public noncomputable def v20t29 : Nat → Nat := tideRow% "p2s0t29.bin"

set_option profiler true in
public noncomputable def v20t30 : Nat → Nat := tideRow% "p2s0t30.bin"

set_option profiler true in
public noncomputable def v20t31 : Nat → Nat := tideRow% "p2s0t31.bin"

set_option profiler true in
public noncomputable def v20t32 : Nat → Nat := tideRow% "p2s0t32.bin"

set_option profiler true in
public noncomputable def v20t33 : Nat → Nat := tideRow% "p2s0t33.bin"

set_option profiler true in
public noncomputable def v20t34 : Nat → Nat := tideRow% "p2s0t34.bin"

set_option profiler true in
public noncomputable def v20t35 : Nat → Nat := tideRow% "p2s0t35.bin"

set_option profiler true in
public noncomputable def v20t36 : Nat → Nat := tideRow% "p2s0t36.bin"

set_option profiler true in
public noncomputable def v20t37 : Nat → Nat := tideRow% "p2s0t37.bin"

set_option profiler true in
public noncomputable def v20t38 : Nat → Nat := tideRow% "p2s0t38.bin"

private theorem first : v20t38 0 = v20t38 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
