module
public meta import FanTidePackRead

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 250000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1600000

set_option profiler true in
public noncomputable def v31t61 : Nat → Nat := tideRow% "p3s1t61.bin"

set_option profiler true in
public noncomputable def v31t62 : Nat → Nat := tideRow% "p3s1t62.bin"

set_option profiler true in
public noncomputable def v31t63 : Nat → Nat := tideRow% "p3s1t63.bin"

set_option profiler true in
public noncomputable def v31t64 : Nat → Nat := tideRow% "p3s1t64.bin"

set_option profiler true in
public noncomputable def v31t65 : Nat → Nat := tideRow% "p3s1t65.bin"

set_option profiler true in
public noncomputable def v31t66 : Nat → Nat := tideRow% "p3s1t66.bin"

set_option profiler true in
public noncomputable def v31t67 : Nat → Nat := tideRow% "p3s1t67.bin"

set_option profiler true in
public noncomputable def v31t68 : Nat → Nat := tideRow% "p3s1t68.bin"

set_option profiler true in
public noncomputable def v31t69 : Nat → Nat := tideRow% "p3s1t69.bin"

set_option profiler true in
public noncomputable def v31t70 : Nat → Nat := tideRow% "p3s1t70.bin"

set_option profiler true in
public noncomputable def v31t71 : Nat → Nat := tideRow% "p3s1t71.bin"

private theorem first : v31t71 0 = v31t71 0 := rfl
#print axioms first
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
