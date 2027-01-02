module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v20t39 : Nat → Nat := tideRow% "p2s0t39.bin"

set_option profiler true in
public noncomputable def v20t40 : Nat → Nat := tideRow% "p2s0t40.bin"

set_option profiler true in
public noncomputable def v20t41 : Nat → Nat := tideRow% "p2s0t41.bin"

set_option profiler true in
public noncomputable def v20t42 : Nat → Nat := tideRow% "p2s0t42.bin"

set_option profiler true in
public noncomputable def v20t43 : Nat → Nat := tideRow% "p2s0t43.bin"

set_option profiler true in
public noncomputable def v20t44 : Nat → Nat := tideRow% "p2s0t44.bin"

set_option profiler true in
public noncomputable def v20t45 : Nat → Nat := tideRow% "p2s0t45.bin"

set_option profiler true in
public noncomputable def v20t46 : Nat → Nat := tideRow% "p2s0t46.bin"

set_option profiler true in
public noncomputable def v20t47 : Nat → Nat := tideRow% "p2s0t47.bin"

set_option profiler true in
public noncomputable def v20t48 : Nat → Nat := tideRow% "p2s0t48.bin"

set_option profiler true in
public noncomputable def v20t49 : Nat → Nat := tideRow% "p2s0t49.bin"

set_option profiler true in
public noncomputable def v20t50 : Nat → Nat := tideRow% "p2s0t50.bin"

private theorem first : v20t50 0 = v20t50 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
