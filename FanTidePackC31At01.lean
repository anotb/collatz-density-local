module
public import FanTidePackRaw
public import FanTidePackD31At01
import all FanTidePackD31At01

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack.Raw
set_option maxHeartbeats 260000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1500000

set_option profiler true in
private theorem s1h0 : sweep 13 0 (view 13 3 1 0 nil nil nil nil) v31t01 583282531 0 243 = true := by
  decide +kernel

public theorem c31t01 : Good 13 3 1 0 nil nil nil nil v31t01 583282531 :=
  (piece s1h0)
#print axioms c31t01

set_option profiler true in
private theorem s2h0 : sweep 13 1 (view 13 3 1 1 v31t01 nil nil nil) v31t02 583282531 0 243 = true := by
  decide +kernel

public theorem c31t02 : Good 13 3 1 1 v31t01 nil nil nil v31t02 583282531 :=
  (piece s2h0)
#print axioms c31t02

set_option profiler true in
private theorem s3h0 : sweep 13 2 (view 13 3 1 2 v31t02 v31t01 nil nil) v31t03 583282531 0 243 = true := by
  decide +kernel

public theorem c31t03 : Good 13 3 1 2 v31t02 v31t01 nil nil v31t03 583282531 :=
  (piece s3h0)
#print axioms c31t03

set_option profiler true in
private theorem s4h0 : sweep 13 3 (view 13 3 1 3 v31t03 v31t02 v31t01 nil) v31t04 583282531 0 243 = true := by
  decide +kernel

public theorem c31t04 : Good 13 3 1 3 v31t03 v31t02 v31t01 nil v31t04 583282531 :=
  (piece s4h0)
#print axioms c31t04

set_option profiler true in
private theorem s5h0 : sweep 13 4 (view 13 3 1 4 v31t04 v31t03 v31t02 v31t01) v31t05 577484385 0 243 = true := by
  decide +kernel

public theorem c31t05 : Good 13 3 1 4 v31t04 v31t03 v31t02 v31t01 v31t05 577484385 :=
  (piece s5h0)
#print axioms c31t05

set_option profiler true in
private theorem s6h0 : sweep 13 5 (view 13 3 1 5 v31t05 v31t04 v31t03 v31t02) v31t06 577484385 0 243 = true := by
  decide +kernel

public theorem c31t06 : Good 13 3 1 5 v31t05 v31t04 v31t03 v31t02 v31t06 577484385 :=
  (piece s6h0)
#print axioms c31t06

set_option profiler true in
private theorem s7h0 : sweep 13 6 (view 13 3 1 6 v31t06 v31t05 v31t04 v31t03) v31t07 574107573 0 243 = true := by
  decide +kernel

public theorem c31t07 : Good 13 3 1 6 v31t06 v31t05 v31t04 v31t03 v31t07 574107573 :=
  (piece s7h0)
#print axioms c31t07

set_option profiler true in
private theorem s8h0 : sweep 13 7 (view 13 3 1 7 v31t07 v31t06 v31t05 v31t04) v31t08 571440148 0 243 = true := by
  decide +kernel

public theorem c31t08 : Good 13 3 1 7 v31t07 v31t06 v31t05 v31t04 v31t08 571440148 :=
  (piece s8h0)
#print axioms c31t08

set_option profiler true in
private theorem s9h0 : sweep 13 8 (view 13 3 1 8 v31t08 v31t07 v31t06 v31t05) v31t09 569386539 0 243 = true := by
  decide +kernel

public theorem c31t09 : Good 13 3 1 8 v31t08 v31t07 v31t06 v31t05 v31t09 569386539 :=
  (piece s9h0)
#print axioms c31t09

set_option profiler true in
private theorem s10h0 : sweep 13 9 (view 13 3 1 9 v31t09 v31t08 v31t07 v31t06) v31t10 569386539 0 243 = true := by
  decide +kernel

public theorem c31t10 : Good 13 3 1 9 v31t09 v31t08 v31t07 v31t06 v31t10 569386539 :=
  (piece s10h0)
#print axioms c31t10

set_option profiler true in
private theorem s11h0 : sweep 13 10 (view 13 3 1 10 v31t10 v31t09 v31t08 v31t07) v31t11 566627263 0 243 = true := by
  decide +kernel

public theorem c31t11 : Good 13 3 1 10 v31t10 v31t09 v31t08 v31t07 v31t11 566627263 :=
  (piece s11h0)
#print axioms c31t11

set_option profiler true in
private theorem s12h0 : sweep 13 11 (view 13 3 1 11 v31t11 v31t10 v31t09 v31t08) v31t12 566627263 0 243 = true := by
  decide +kernel

public theorem c31t12 : Good 13 3 1 11 v31t11 v31t10 v31t09 v31t08 v31t12 566627263 :=
  (piece s12h0)
#print axioms c31t12

end CollatzLocal.TritCube.Path.Fan.Tide.Pack.Raw
