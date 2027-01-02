module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v30t01 : Nat → Nat := tideRow% "p3s0t01.bin"

set_option profiler true in
public noncomputable def v30t02 : Nat → Nat := tideRow% "p3s0t02.bin"

set_option profiler true in
public noncomputable def v30t03 : Nat → Nat := tideRow% "p3s0t03.bin"

set_option profiler true in
public noncomputable def v30t04 : Nat → Nat := tideRow% "p3s0t04.bin"

set_option profiler true in
public noncomputable def v30t05 : Nat → Nat := tideRow% "p3s0t05.bin"

set_option profiler true in
public noncomputable def v30t06 : Nat → Nat := tideRow% "p3s0t06.bin"

set_option profiler true in
public noncomputable def v30t07 : Nat → Nat := tideRow% "p3s0t07.bin"

set_option profiler true in
public noncomputable def v30t08 : Nat → Nat := tideRow% "p3s0t08.bin"

set_option profiler true in
public noncomputable def v30t09 : Nat → Nat := tideRow% "p3s0t09.bin"

set_option profiler true in
public noncomputable def v30t10 : Nat → Nat := tideRow% "p3s0t10.bin"

set_option profiler true in
public noncomputable def v30t11 : Nat → Nat := tideRow% "p3s0t11.bin"

set_option profiler true in
public noncomputable def v30t12 : Nat → Nat := tideRow% "p3s0t12.bin"

private theorem first : v30t12 0 = v30t12 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
