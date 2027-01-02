module
public import FanTidePackRaw
public import FanTidePackD20T01
import all FanTidePackD20T01

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack.Raw
set_option maxHeartbeats 260000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1500000

set_option profiler true in
private theorem h0 : sweep 13 0 (view 13 2 0 0 nil nil nil nil) v20t01 492402476 0 243 = true := by
  decide +kernel

public theorem c20t01 : Good 13 2 0 0 nil nil nil nil v20t01 492402476 :=
  (piece h0)

#print axioms c20t01
end CollatzLocal.TritCube.Path.Fan.Tide.Pack.Raw
