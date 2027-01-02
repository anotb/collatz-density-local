module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v30t13 : Nat → Nat := tideRow% "p3s0t13.bin"

set_option profiler true in
public noncomputable def v30t14 : Nat → Nat := tideRow% "p3s0t14.bin"

set_option profiler true in
public noncomputable def v30t15 : Nat → Nat := tideRow% "p3s0t15.bin"

set_option profiler true in
public noncomputable def v30t16 : Nat → Nat := tideRow% "p3s0t16.bin"

set_option profiler true in
public noncomputable def v30t17 : Nat → Nat := tideRow% "p3s0t17.bin"

set_option profiler true in
public noncomputable def v30t18 : Nat → Nat := tideRow% "p3s0t18.bin"

set_option profiler true in
public noncomputable def v30t19 : Nat → Nat := tideRow% "p3s0t19.bin"

set_option profiler true in
public noncomputable def v30t20 : Nat → Nat := tideRow% "p3s0t20.bin"

set_option profiler true in
public noncomputable def v30t21 : Nat → Nat := tideRow% "p3s0t21.bin"

set_option profiler true in
public noncomputable def v30t22 : Nat → Nat := tideRow% "p3s0t22.bin"

set_option profiler true in
public noncomputable def v30t23 : Nat → Nat := tideRow% "p3s0t23.bin"

set_option profiler true in
public noncomputable def v30t24 : Nat → Nat := tideRow% "p3s0t24.bin"

private theorem first : v30t24 0 = v30t24 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
