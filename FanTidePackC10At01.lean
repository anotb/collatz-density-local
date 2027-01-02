module
public import FanTidePackRaw
public import FanTidePackD10At01
import all FanTidePackD10At01

namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack.Raw
set_option maxHeartbeats 260000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1500000

set_option profiler true in
private theorem s1h0 : sweep 16 0 (view 16 1 0 0 nil nil nil nil) v10t01 740628785 0 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s1h243 : sweep 16 0 (view 16 1 0 0 nil nil nil nil) v10t01 740628785 243 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s1h486 : sweep 16 0 (view 16 1 0 0 nil nil nil nil) v10t01 740628785 486 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s1h729 : sweep 16 0 (view 16 1 0 0 nil nil nil nil) v10t01 740628785 729 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s1h972 : sweep 16 0 (view 16 1 0 0 nil nil nil nil) v10t01 740628785 972 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s1h1215 : sweep 16 0 (view 16 1 0 0 nil nil nil nil) v10t01 740628785 1215 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s1h1458 : sweep 16 0 (view 16 1 0 0 nil nil nil nil) v10t01 740628785 1458 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s1h1701 : sweep 16 0 (view 16 1 0 0 nil nil nil nil) v10t01 740628785 1701 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s1h1944 : sweep 16 0 (view 16 1 0 0 nil nil nil nil) v10t01 740628785 1944 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s1h2187 : sweep 16 0 (view 16 1 0 0 nil nil nil nil) v10t01 740628785 2187 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s1h2430 : sweep 16 0 (view 16 1 0 0 nil nil nil nil) v10t01 740628785 2430 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s1h2673 : sweep 16 0 (view 16 1 0 0 nil nil nil nil) v10t01 740628785 2673 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s1h2916 : sweep 16 0 (view 16 1 0 0 nil nil nil nil) v10t01 740628785 2916 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s1h3159 : sweep 16 0 (view 16 1 0 0 nil nil nil nil) v10t01 740628785 3159 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s1h3402 : sweep 16 0 (view 16 1 0 0 nil nil nil nil) v10t01 740628785 3402 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s1h3645 : sweep 16 0 (view 16 1 0 0 nil nil nil nil) v10t01 740628785 3645 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s1h3888 : sweep 16 0 (view 16 1 0 0 nil nil nil nil) v10t01 740628785 3888 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s1h4131 : sweep 16 0 (view 16 1 0 0 nil nil nil nil) v10t01 740628785 4131 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s1h4374 : sweep 16 0 (view 16 1 0 0 nil nil nil nil) v10t01 740628785 4374 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s1h4617 : sweep 16 0 (view 16 1 0 0 nil nil nil nil) v10t01 740628785 4617 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s1h4860 : sweep 16 0 (view 16 1 0 0 nil nil nil nil) v10t01 740628785 4860 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s1h5103 : sweep 16 0 (view 16 1 0 0 nil nil nil nil) v10t01 740628785 5103 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s1h5346 : sweep 16 0 (view 16 1 0 0 nil nil nil nil) v10t01 740628785 5346 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s1h5589 : sweep 16 0 (view 16 1 0 0 nil nil nil nil) v10t01 740628785 5589 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s1h5832 : sweep 16 0 (view 16 1 0 0 nil nil nil nil) v10t01 740628785 5832 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s1h6075 : sweep 16 0 (view 16 1 0 0 nil nil nil nil) v10t01 740628785 6075 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s1h6318 : sweep 16 0 (view 16 1 0 0 nil nil nil nil) v10t01 740628785 6318 243 = true := by
  decide +kernel

public theorem c10t01 : Good 16 1 0 0 nil nil nil nil v10t01 740628785 :=
  (EqAt.join (EqAt.join (EqAt.join (EqAt.join (piece s1h0) (EqAt.join (piece s1h243) (piece s1h486))) (EqAt.join (piece s1h729) (EqAt.join (piece s1h972) (piece s1h1215)))) (EqAt.join (EqAt.join (piece s1h1458) (EqAt.join (piece s1h1701) (piece s1h1944))) (EqAt.join (EqAt.join (piece s1h2187) (piece s1h2430)) (EqAt.join (piece s1h2673) (piece s1h2916))))) (EqAt.join (EqAt.join (EqAt.join (piece s1h3159) (EqAt.join (piece s1h3402) (piece s1h3645))) (EqAt.join (EqAt.join (piece s1h3888) (piece s1h4131)) (EqAt.join (piece s1h4374) (piece s1h4617)))) (EqAt.join (EqAt.join (piece s1h4860) (EqAt.join (piece s1h5103) (piece s1h5346))) (EqAt.join (EqAt.join (piece s1h5589) (piece s1h5832)) (EqAt.join (piece s1h6075) (piece s1h6318))))))
#print axioms c10t01

set_option profiler true in
private theorem s2h0 : sweep 16 1 (view 16 1 0 1 v10t01 nil nil nil) v10t02 730783283 0 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s2h243 : sweep 16 1 (view 16 1 0 1 v10t01 nil nil nil) v10t02 730783283 243 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s2h486 : sweep 16 1 (view 16 1 0 1 v10t01 nil nil nil) v10t02 730783283 486 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s2h729 : sweep 16 1 (view 16 1 0 1 v10t01 nil nil nil) v10t02 730783283 729 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s2h972 : sweep 16 1 (view 16 1 0 1 v10t01 nil nil nil) v10t02 730783283 972 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s2h1215 : sweep 16 1 (view 16 1 0 1 v10t01 nil nil nil) v10t02 730783283 1215 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s2h1458 : sweep 16 1 (view 16 1 0 1 v10t01 nil nil nil) v10t02 730783283 1458 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s2h1701 : sweep 16 1 (view 16 1 0 1 v10t01 nil nil nil) v10t02 730783283 1701 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s2h1944 : sweep 16 1 (view 16 1 0 1 v10t01 nil nil nil) v10t02 730783283 1944 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s2h2187 : sweep 16 1 (view 16 1 0 1 v10t01 nil nil nil) v10t02 730783283 2187 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s2h2430 : sweep 16 1 (view 16 1 0 1 v10t01 nil nil nil) v10t02 730783283 2430 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s2h2673 : sweep 16 1 (view 16 1 0 1 v10t01 nil nil nil) v10t02 730783283 2673 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s2h2916 : sweep 16 1 (view 16 1 0 1 v10t01 nil nil nil) v10t02 730783283 2916 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s2h3159 : sweep 16 1 (view 16 1 0 1 v10t01 nil nil nil) v10t02 730783283 3159 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s2h3402 : sweep 16 1 (view 16 1 0 1 v10t01 nil nil nil) v10t02 730783283 3402 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s2h3645 : sweep 16 1 (view 16 1 0 1 v10t01 nil nil nil) v10t02 730783283 3645 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s2h3888 : sweep 16 1 (view 16 1 0 1 v10t01 nil nil nil) v10t02 730783283 3888 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s2h4131 : sweep 16 1 (view 16 1 0 1 v10t01 nil nil nil) v10t02 730783283 4131 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s2h4374 : sweep 16 1 (view 16 1 0 1 v10t01 nil nil nil) v10t02 730783283 4374 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s2h4617 : sweep 16 1 (view 16 1 0 1 v10t01 nil nil nil) v10t02 730783283 4617 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s2h4860 : sweep 16 1 (view 16 1 0 1 v10t01 nil nil nil) v10t02 730783283 4860 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s2h5103 : sweep 16 1 (view 16 1 0 1 v10t01 nil nil nil) v10t02 730783283 5103 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s2h5346 : sweep 16 1 (view 16 1 0 1 v10t01 nil nil nil) v10t02 730783283 5346 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s2h5589 : sweep 16 1 (view 16 1 0 1 v10t01 nil nil nil) v10t02 730783283 5589 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s2h5832 : sweep 16 1 (view 16 1 0 1 v10t01 nil nil nil) v10t02 730783283 5832 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s2h6075 : sweep 16 1 (view 16 1 0 1 v10t01 nil nil nil) v10t02 730783283 6075 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s2h6318 : sweep 16 1 (view 16 1 0 1 v10t01 nil nil nil) v10t02 730783283 6318 243 = true := by
  decide +kernel

public theorem c10t02 : Good 16 1 0 1 v10t01 nil nil nil v10t02 730783283 :=
  (EqAt.join (EqAt.join (EqAt.join (EqAt.join (piece s2h0) (EqAt.join (piece s2h243) (piece s2h486))) (EqAt.join (piece s2h729) (EqAt.join (piece s2h972) (piece s2h1215)))) (EqAt.join (EqAt.join (piece s2h1458) (EqAt.join (piece s2h1701) (piece s2h1944))) (EqAt.join (EqAt.join (piece s2h2187) (piece s2h2430)) (EqAt.join (piece s2h2673) (piece s2h2916))))) (EqAt.join (EqAt.join (EqAt.join (piece s2h3159) (EqAt.join (piece s2h3402) (piece s2h3645))) (EqAt.join (EqAt.join (piece s2h3888) (piece s2h4131)) (EqAt.join (piece s2h4374) (piece s2h4617)))) (EqAt.join (EqAt.join (piece s2h4860) (EqAt.join (piece s2h5103) (piece s2h5346))) (EqAt.join (EqAt.join (piece s2h5589) (piece s2h5832)) (EqAt.join (piece s2h6075) (piece s2h6318))))))
#print axioms c10t02

set_option profiler true in
private theorem s3h0 : sweep 16 2 (view 16 1 0 2 v10t02 v10t01 nil nil) v10t03 730783283 0 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s3h243 : sweep 16 2 (view 16 1 0 2 v10t02 v10t01 nil nil) v10t03 730783283 243 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s3h486 : sweep 16 2 (view 16 1 0 2 v10t02 v10t01 nil nil) v10t03 730783283 486 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s3h729 : sweep 16 2 (view 16 1 0 2 v10t02 v10t01 nil nil) v10t03 730783283 729 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s3h972 : sweep 16 2 (view 16 1 0 2 v10t02 v10t01 nil nil) v10t03 730783283 972 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s3h1215 : sweep 16 2 (view 16 1 0 2 v10t02 v10t01 nil nil) v10t03 730783283 1215 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s3h1458 : sweep 16 2 (view 16 1 0 2 v10t02 v10t01 nil nil) v10t03 730783283 1458 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s3h1701 : sweep 16 2 (view 16 1 0 2 v10t02 v10t01 nil nil) v10t03 730783283 1701 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s3h1944 : sweep 16 2 (view 16 1 0 2 v10t02 v10t01 nil nil) v10t03 730783283 1944 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s3h2187 : sweep 16 2 (view 16 1 0 2 v10t02 v10t01 nil nil) v10t03 730783283 2187 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s3h2430 : sweep 16 2 (view 16 1 0 2 v10t02 v10t01 nil nil) v10t03 730783283 2430 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s3h2673 : sweep 16 2 (view 16 1 0 2 v10t02 v10t01 nil nil) v10t03 730783283 2673 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s3h2916 : sweep 16 2 (view 16 1 0 2 v10t02 v10t01 nil nil) v10t03 730783283 2916 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s3h3159 : sweep 16 2 (view 16 1 0 2 v10t02 v10t01 nil nil) v10t03 730783283 3159 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s3h3402 : sweep 16 2 (view 16 1 0 2 v10t02 v10t01 nil nil) v10t03 730783283 3402 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s3h3645 : sweep 16 2 (view 16 1 0 2 v10t02 v10t01 nil nil) v10t03 730783283 3645 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s3h3888 : sweep 16 2 (view 16 1 0 2 v10t02 v10t01 nil nil) v10t03 730783283 3888 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s3h4131 : sweep 16 2 (view 16 1 0 2 v10t02 v10t01 nil nil) v10t03 730783283 4131 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s3h4374 : sweep 16 2 (view 16 1 0 2 v10t02 v10t01 nil nil) v10t03 730783283 4374 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s3h4617 : sweep 16 2 (view 16 1 0 2 v10t02 v10t01 nil nil) v10t03 730783283 4617 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s3h4860 : sweep 16 2 (view 16 1 0 2 v10t02 v10t01 nil nil) v10t03 730783283 4860 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s3h5103 : sweep 16 2 (view 16 1 0 2 v10t02 v10t01 nil nil) v10t03 730783283 5103 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s3h5346 : sweep 16 2 (view 16 1 0 2 v10t02 v10t01 nil nil) v10t03 730783283 5346 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s3h5589 : sweep 16 2 (view 16 1 0 2 v10t02 v10t01 nil nil) v10t03 730783283 5589 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s3h5832 : sweep 16 2 (view 16 1 0 2 v10t02 v10t01 nil nil) v10t03 730783283 5832 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s3h6075 : sweep 16 2 (view 16 1 0 2 v10t02 v10t01 nil nil) v10t03 730783283 6075 243 = true := by
  decide +kernel

set_option profiler true in
private theorem s3h6318 : sweep 16 2 (view 16 1 0 2 v10t02 v10t01 nil nil) v10t03 730783283 6318 243 = true := by
  decide +kernel

public theorem c10t03 : Good 16 1 0 2 v10t02 v10t01 nil nil v10t03 730783283 :=
  (EqAt.join (EqAt.join (EqAt.join (EqAt.join (piece s3h0) (EqAt.join (piece s3h243) (piece s3h486))) (EqAt.join (piece s3h729) (EqAt.join (piece s3h972) (piece s3h1215)))) (EqAt.join (EqAt.join (piece s3h1458) (EqAt.join (piece s3h1701) (piece s3h1944))) (EqAt.join (EqAt.join (piece s3h2187) (piece s3h2430)) (EqAt.join (piece s3h2673) (piece s3h2916))))) (EqAt.join (EqAt.join (EqAt.join (piece s3h3159) (EqAt.join (piece s3h3402) (piece s3h3645))) (EqAt.join (EqAt.join (piece s3h3888) (piece s3h4131)) (EqAt.join (piece s3h4374) (piece s3h4617)))) (EqAt.join (EqAt.join (piece s3h4860) (EqAt.join (piece s3h5103) (piece s3h5346))) (EqAt.join (EqAt.join (piece s3h5589) (piece s3h5832)) (EqAt.join (piece s3h6075) (piece s3h6318))))))
#print axioms c10t03

end CollatzLocal.TritCube.Path.Fan.Tide.Pack.Raw
