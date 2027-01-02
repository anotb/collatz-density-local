module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v20t63 : Nat → Nat := tideRow% "p2s0t63.bin"

set_option profiler true in
public noncomputable def v20t64 : Nat → Nat := tideRow% "p2s0t64.bin"

set_option profiler true in
public noncomputable def v20t65 : Nat → Nat := tideRow% "p2s0t65.bin"

set_option profiler true in
public noncomputable def v20t66 : Nat → Nat := tideRow% "p2s0t66.bin"

set_option profiler true in
public noncomputable def v20t67 : Nat → Nat := tideRow% "p2s0t67.bin"

set_option profiler true in
public noncomputable def v20t68 : Nat → Nat := tideRow% "p2s0t68.bin"

set_option profiler true in
public noncomputable def v20t69 : Nat → Nat := tideRow% "p2s0t69.bin"

set_option profiler true in
public noncomputable def v20t70 : Nat → Nat := tideRow% "p2s0t70.bin"

set_option profiler true in
public noncomputable def v20t71 : Nat → Nat := tideRow% "p2s0t71.bin"

private theorem first : v20t71 0 = v20t71 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
