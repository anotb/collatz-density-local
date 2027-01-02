module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v31t01 : Nat → Nat := tideRow% "p3s1t01.bin"

set_option profiler true in
public noncomputable def v31t02 : Nat → Nat := tideRow% "p3s1t02.bin"

set_option profiler true in
public noncomputable def v31t03 : Nat → Nat := tideRow% "p3s1t03.bin"

set_option profiler true in
public noncomputable def v31t04 : Nat → Nat := tideRow% "p3s1t04.bin"

set_option profiler true in
public noncomputable def v31t05 : Nat → Nat := tideRow% "p3s1t05.bin"

set_option profiler true in
public noncomputable def v31t06 : Nat → Nat := tideRow% "p3s1t06.bin"

set_option profiler true in
public noncomputable def v31t07 : Nat → Nat := tideRow% "p3s1t07.bin"

set_option profiler true in
public noncomputable def v31t08 : Nat → Nat := tideRow% "p3s1t08.bin"

set_option profiler true in
public noncomputable def v31t09 : Nat → Nat := tideRow% "p3s1t09.bin"

set_option profiler true in
public noncomputable def v31t10 : Nat → Nat := tideRow% "p3s1t10.bin"

set_option profiler true in
public noncomputable def v31t11 : Nat → Nat := tideRow% "p3s1t11.bin"

set_option profiler true in
public noncomputable def v31t12 : Nat → Nat := tideRow% "p3s1t12.bin"

private theorem first : v31t12 0 = v31t12 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
