module
public import FanTidePackRaw
public import FanTidePackD30At01
import all FanTidePackD30At01

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack.Raw
set_option maxHeartbeats 260000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1500000

set_option profiler true in
private theorem s1h0 : sweep 13 0 (view 13 3 0 0 nil nil nil nil) v30t01 582661282 0 243 = true := by
  decide +kernel

public theorem c30t01 : Good 13 3 0 0 nil nil nil nil v30t01 582661282 :=
  (piece s1h0)
#print axioms c30t01

set_option profiler true in
private theorem s2h0 : sweep 13 1 (view 13 3 0 1 v30t01 nil nil nil) v30t02 576996042 0 243 = true := by
  decide +kernel

public theorem c30t02 : Good 13 3 0 1 v30t01 nil nil nil v30t02 576996042 :=
  (piece s2h0)
#print axioms c30t02

set_option profiler true in
private theorem s3h0 : sweep 13 2 (view 13 3 0 2 v30t02 v30t01 nil nil) v30t03 576996042 0 243 = true := by
  decide +kernel

public theorem c30t03 : Good 13 3 0 2 v30t02 v30t01 nil nil v30t03 576996042 :=
  (piece s3h0)
#print axioms c30t03

set_option profiler true in
private theorem s4h0 : sweep 13 3 (view 13 3 0 3 v30t03 v30t02 v30t01 nil) v30t04 576996042 0 243 = true := by
  decide +kernel

public theorem c30t04 : Good 13 3 0 3 v30t03 v30t02 v30t01 nil v30t04 576996042 :=
  (piece s4h0)
#print axioms c30t04

set_option profiler true in
private theorem s5h0 : sweep 13 4 (view 13 3 0 4 v30t04 v30t03 v30t02 v30t01) v30t05 576996042 0 243 = true := by
  decide +kernel

public theorem c30t05 : Good 13 3 0 4 v30t04 v30t03 v30t02 v30t01 v30t05 576996042 :=
  (piece s5h0)
#print axioms c30t05

set_option profiler true in
private theorem s6h0 : sweep 13 5 (view 13 3 0 5 v30t05 v30t04 v30t03 v30t02) v30t06 570907746 0 243 = true := by
  decide +kernel

public theorem c30t06 : Good 13 3 0 5 v30t05 v30t04 v30t03 v30t02 v30t06 570907746 :=
  (piece s6h0)
#print axioms c30t06

set_option profiler true in
private theorem s7h0 : sweep 13 6 (view 13 3 0 6 v30t06 v30t05 v30t04 v30t03) v30t07 566593825 0 243 = true := by
  decide +kernel

public theorem c30t07 : Good 13 3 0 6 v30t06 v30t05 v30t04 v30t03 v30t07 566593825 :=
  (piece s7h0)
#print axioms c30t07

set_option profiler true in
private theorem s8h0 : sweep 13 7 (view 13 3 0 7 v30t07 v30t06 v30t05 v30t04) v30t08 562384171 0 243 = true := by
  decide +kernel

public theorem c30t08 : Good 13 3 0 7 v30t07 v30t06 v30t05 v30t04 v30t08 562384171 :=
  (piece s8h0)
#print axioms c30t08

set_option profiler true in
private theorem s9h0 : sweep 13 8 (view 13 3 0 8 v30t08 v30t07 v30t06 v30t05) v30t09 562384171 0 243 = true := by
  decide +kernel

public theorem c30t09 : Good 13 3 0 8 v30t08 v30t07 v30t06 v30t05 v30t09 562384171 :=
  (piece s9h0)
#print axioms c30t09

set_option profiler true in
private theorem s10h0 : sweep 13 9 (view 13 3 0 9 v30t09 v30t08 v30t07 v30t06) v30t10 553589486 0 243 = true := by
  decide +kernel

public theorem c30t10 : Good 13 3 0 9 v30t09 v30t08 v30t07 v30t06 v30t10 553589486 :=
  (piece s10h0)
#print axioms c30t10

set_option profiler true in
private theorem s11h0 : sweep 13 10 (view 13 3 0 10 v30t10 v30t09 v30t08 v30t07) v30t11 552613871 0 243 = true := by
  decide +kernel

public theorem c30t11 : Good 13 3 0 10 v30t10 v30t09 v30t08 v30t07 v30t11 552613871 :=
  (piece s11h0)
#print axioms c30t11

set_option profiler true in
private theorem s12h0 : sweep 13 11 (view 13 3 0 11 v30t11 v30t10 v30t09 v30t08) v30t12 552486827 0 243 = true := by
  decide +kernel

public theorem c30t12 : Good 13 3 0 11 v30t11 v30t10 v30t09 v30t08 v30t12 552486827 :=
  (piece s12h0)
#print axioms c30t12

end CollatzLocal.TritCube.Path.Fan.Tide.Pack.Raw
