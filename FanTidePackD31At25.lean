module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v31t25 : Nat → Nat := tideRow% "p3s1t25.bin"

set_option profiler true in
public noncomputable def v31t26 : Nat → Nat := tideRow% "p3s1t26.bin"

set_option profiler true in
public noncomputable def v31t27 : Nat → Nat := tideRow% "p3s1t27.bin"

set_option profiler true in
public noncomputable def v31t28 : Nat → Nat := tideRow% "p3s1t28.bin"

set_option profiler true in
public noncomputable def v31t29 : Nat → Nat := tideRow% "p3s1t29.bin"

set_option profiler true in
public noncomputable def v31t30 : Nat → Nat := tideRow% "p3s1t30.bin"

set_option profiler true in
public noncomputable def v31t31 : Nat → Nat := tideRow% "p3s1t31.bin"

set_option profiler true in
public noncomputable def v31t32 : Nat → Nat := tideRow% "p3s1t32.bin"

set_option profiler true in
public noncomputable def v31t33 : Nat → Nat := tideRow% "p3s1t33.bin"

set_option profiler true in
public noncomputable def v31t34 : Nat → Nat := tideRow% "p3s1t34.bin"

set_option profiler true in
public noncomputable def v31t35 : Nat → Nat := tideRow% "p3s1t35.bin"

set_option profiler true in
public noncomputable def v31t36 : Nat → Nat := tideRow% "p3s1t36.bin"

private theorem first : v31t36 0 = v31t36 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
