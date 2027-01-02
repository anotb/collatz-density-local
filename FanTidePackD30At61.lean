module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v30t61 : Nat → Nat := tideRow% "p3s0t61.bin"

set_option profiler true in
public noncomputable def v30t62 : Nat → Nat := tideRow% "p3s0t62.bin"

set_option profiler true in
public noncomputable def v30t63 : Nat → Nat := tideRow% "p3s0t63.bin"

set_option profiler true in
public noncomputable def v30t64 : Nat → Nat := tideRow% "p3s0t64.bin"

set_option profiler true in
public noncomputable def v30t65 : Nat → Nat := tideRow% "p3s0t65.bin"

set_option profiler true in
public noncomputable def v30t66 : Nat → Nat := tideRow% "p3s0t66.bin"

set_option profiler true in
public noncomputable def v30t67 : Nat → Nat := tideRow% "p3s0t67.bin"

set_option profiler true in
public noncomputable def v30t68 : Nat → Nat := tideRow% "p3s0t68.bin"

set_option profiler true in
public noncomputable def v30t69 : Nat → Nat := tideRow% "p3s0t69.bin"

set_option profiler true in
public noncomputable def v30t70 : Nat → Nat := tideRow% "p3s0t70.bin"

set_option profiler true in
public noncomputable def v30t71 : Nat → Nat := tideRow% "p3s0t71.bin"

private theorem first : v30t71 0 = v30t71 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
