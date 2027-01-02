module
public import FanTidePackRaw
public import FanTidePackD20At03
import all FanTidePackD20At03
public import FanTidePackD20T01
import all FanTidePackD20T01
public import FanTidePackD20T02
import all FanTidePackD20T02

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack.Raw
set_option maxHeartbeats 260000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1500000

set_option profiler true in
private theorem s3h0 : sweep 13 2 (view 13 2 0 2 v20t02 v20t01 nil nil) v20t03 491577257 0 243 = true := by
  decide +kernel

public theorem c20t03 : Good 13 2 0 2 v20t02 v20t01 nil nil v20t03 491577257 :=
  (piece s3h0)
#print axioms c20t03

set_option profiler true in
private theorem s4h0 : sweep 13 3 (view 13 2 0 3 v20t03 v20t02 v20t01 nil) v20t04 485651418 0 243 = true := by
  decide +kernel

public theorem c20t04 : Good 13 2 0 3 v20t03 v20t02 v20t01 nil v20t04 485651418 :=
  (piece s4h0)
#print axioms c20t04

set_option profiler true in
private theorem s5h0 : sweep 13 4 (view 13 2 0 4 v20t04 v20t03 v20t02 v20t01) v20t05 485118974 0 243 = true := by
  decide +kernel

public theorem c20t05 : Good 13 2 0 4 v20t04 v20t03 v20t02 v20t01 v20t05 485118974 :=
  (piece s5h0)
#print axioms c20t05

set_option profiler true in
private theorem s6h0 : sweep 13 5 (view 13 2 0 5 v20t05 v20t04 v20t03 v20t02) v20t06 482067703 0 243 = true := by
  decide +kernel

public theorem c20t06 : Good 13 2 0 5 v20t05 v20t04 v20t03 v20t02 v20t06 482067703 :=
  (piece s6h0)
#print axioms c20t06

set_option profiler true in
private theorem s7h0 : sweep 13 6 (view 13 2 0 6 v20t06 v20t05 v20t04 v20t03) v20t07 481162247 0 243 = true := by
  decide +kernel

public theorem c20t07 : Good 13 2 0 6 v20t06 v20t05 v20t04 v20t03 v20t07 481162247 :=
  (piece s7h0)
#print axioms c20t07

set_option profiler true in
private theorem s8h0 : sweep 13 7 (view 13 2 0 7 v20t07 v20t06 v20t05 v20t04) v20t08 481162247 0 243 = true := by
  decide +kernel

public theorem c20t08 : Good 13 2 0 7 v20t07 v20t06 v20t05 v20t04 v20t08 481162247 :=
  (piece s8h0)
#print axioms c20t08

set_option profiler true in
private theorem s9h0 : sweep 13 8 (view 13 2 0 8 v20t08 v20t07 v20t06 v20t05) v20t09 480050143 0 243 = true := by
  decide +kernel

public theorem c20t09 : Good 13 2 0 8 v20t08 v20t07 v20t06 v20t05 v20t09 480050143 :=
  (piece s9h0)
#print axioms c20t09

set_option profiler true in
private theorem s10h0 : sweep 13 9 (view 13 2 0 9 v20t09 v20t08 v20t07 v20t06) v20t10 478305386 0 243 = true := by
  decide +kernel

public theorem c20t10 : Good 13 2 0 9 v20t09 v20t08 v20t07 v20t06 v20t10 478305386 :=
  (piece s10h0)
#print axioms c20t10

set_option profiler true in
private theorem s11h0 : sweep 13 10 (view 13 2 0 10 v20t10 v20t09 v20t08 v20t07) v20t11 477359367 0 243 = true := by
  decide +kernel

public theorem c20t11 : Good 13 2 0 10 v20t10 v20t09 v20t08 v20t07 v20t11 477359367 :=
  (piece s11h0)
#print axioms c20t11

set_option profiler true in
private theorem s12h0 : sweep 13 11 (view 13 2 0 11 v20t11 v20t10 v20t09 v20t08) v20t12 477060913 0 243 = true := by
  decide +kernel

public theorem c20t12 : Good 13 2 0 11 v20t11 v20t10 v20t09 v20t08 v20t12 477060913 :=
  (piece s12h0)
#print axioms c20t12

set_option profiler true in
private theorem s13h0 : sweep 13 12 (view 13 2 0 12 v20t12 v20t11 v20t10 v20t09) v20t13 477060913 0 243 = true := by
  decide +kernel

public theorem c20t13 : Good 13 2 0 12 v20t12 v20t11 v20t10 v20t09 v20t13 477060913 :=
  (piece s13h0)
#print axioms c20t13

set_option profiler true in
private theorem s14h0 : sweep 13 13 (view 13 2 0 13 v20t13 v20t12 v20t11 v20t10) v20t14 476179417 0 243 = true := by
  decide +kernel

public theorem c20t14 : Good 13 2 0 13 v20t13 v20t12 v20t11 v20t10 v20t14 476179417 :=
  (piece s14h0)
#print axioms c20t14

end CollatzLocal.TritCube.Path.Fan.Tide.Pack.Raw
