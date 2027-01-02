module
public import FanTidePackRaw
public import FanTidePackD20T01
import all FanTidePackD20T01
public import FanTidePackD20T02
import all FanTidePackD20T02

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack.Raw
set_option maxHeartbeats 260000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1500000

set_option profiler true in
private theorem h0 : sweep 13 1 (view 13 2 0 1 v20t01 nil nil nil) v20t02 491577257 0 243 = true := by
  decide +kernel

public theorem c20t02 : Good 13 2 0 1 v20t01 nil nil nil v20t02 491577257 :=
  (piece h0)

#print axioms c20t02
end CollatzLocal.TritCube.Path.Fan.Tide.Pack.Raw
