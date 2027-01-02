module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v30t25 : Nat → Nat := tideRow% "p3s0t25.bin"

set_option profiler true in
public noncomputable def v30t26 : Nat → Nat := tideRow% "p3s0t26.bin"

set_option profiler true in
public noncomputable def v30t27 : Nat → Nat := tideRow% "p3s0t27.bin"

set_option profiler true in
public noncomputable def v30t28 : Nat → Nat := tideRow% "p3s0t28.bin"

set_option profiler true in
public noncomputable def v30t29 : Nat → Nat := tideRow% "p3s0t29.bin"

set_option profiler true in
public noncomputable def v30t30 : Nat → Nat := tideRow% "p3s0t30.bin"

set_option profiler true in
public noncomputable def v30t31 : Nat → Nat := tideRow% "p3s0t31.bin"

set_option profiler true in
public noncomputable def v30t32 : Nat → Nat := tideRow% "p3s0t32.bin"

set_option profiler true in
public noncomputable def v30t33 : Nat → Nat := tideRow% "p3s0t33.bin"

set_option profiler true in
public noncomputable def v30t34 : Nat → Nat := tideRow% "p3s0t34.bin"

set_option profiler true in
public noncomputable def v30t35 : Nat → Nat := tideRow% "p3s0t35.bin"

set_option profiler true in
public noncomputable def v30t36 : Nat → Nat := tideRow% "p3s0t36.bin"

private theorem first : v30t36 0 = v30t36 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
