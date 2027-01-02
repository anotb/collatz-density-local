module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v20t03 : Nat → Nat := tideRow% "p2s0t03.bin"

set_option profiler true in
public noncomputable def v20t04 : Nat → Nat := tideRow% "p2s0t04.bin"

set_option profiler true in
public noncomputable def v20t05 : Nat → Nat := tideRow% "p2s0t05.bin"

set_option profiler true in
public noncomputable def v20t06 : Nat → Nat := tideRow% "p2s0t06.bin"

set_option profiler true in
public noncomputable def v20t07 : Nat → Nat := tideRow% "p2s0t07.bin"

set_option profiler true in
public noncomputable def v20t08 : Nat → Nat := tideRow% "p2s0t08.bin"

set_option profiler true in
public noncomputable def v20t09 : Nat → Nat := tideRow% "p2s0t09.bin"

set_option profiler true in
public noncomputable def v20t10 : Nat → Nat := tideRow% "p2s0t10.bin"

set_option profiler true in
public noncomputable def v20t11 : Nat → Nat := tideRow% "p2s0t11.bin"

set_option profiler true in
public noncomputable def v20t12 : Nat → Nat := tideRow% "p2s0t12.bin"

set_option profiler true in
public noncomputable def v20t13 : Nat → Nat := tideRow% "p2s0t13.bin"

set_option profiler true in
public noncomputable def v20t14 : Nat → Nat := tideRow% "p2s0t14.bin"

private theorem first : v20t14 0 = v20t14 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
