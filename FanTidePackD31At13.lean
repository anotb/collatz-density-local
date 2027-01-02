module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v31t13 : Nat → Nat := tideRow% "p3s1t13.bin"

set_option profiler true in
public noncomputable def v31t14 : Nat → Nat := tideRow% "p3s1t14.bin"

set_option profiler true in
public noncomputable def v31t15 : Nat → Nat := tideRow% "p3s1t15.bin"

set_option profiler true in
public noncomputable def v31t16 : Nat → Nat := tideRow% "p3s1t16.bin"

set_option profiler true in
public noncomputable def v31t17 : Nat → Nat := tideRow% "p3s1t17.bin"

set_option profiler true in
public noncomputable def v31t18 : Nat → Nat := tideRow% "p3s1t18.bin"

set_option profiler true in
public noncomputable def v31t19 : Nat → Nat := tideRow% "p3s1t19.bin"

set_option profiler true in
public noncomputable def v31t20 : Nat → Nat := tideRow% "p3s1t20.bin"

set_option profiler true in
public noncomputable def v31t21 : Nat → Nat := tideRow% "p3s1t21.bin"

set_option profiler true in
public noncomputable def v31t22 : Nat → Nat := tideRow% "p3s1t22.bin"

set_option profiler true in
public noncomputable def v31t23 : Nat → Nat := tideRow% "p3s1t23.bin"

set_option profiler true in
public noncomputable def v31t24 : Nat → Nat := tideRow% "p3s1t24.bin"

private theorem first : v31t24 0 = v31t24 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
