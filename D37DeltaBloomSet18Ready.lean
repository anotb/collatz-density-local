module
public import D37DeltaBloomSet18Run0
public import D37DeltaBloomSet18Run840
public import D37DeltaBloomSet18Run1680
public import D37DeltaBloomSet18Run2520
public import D37DeltaBloomSet18Run3360
public import D37DeltaBloomSet18Run4200
public import D37DeltaBloomSet18Run5040
public import D37DeltaBloomLongWires

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q18Rows : Lite.pack q18.test 2413 5457 = true :=
  (Ladder.pair (f:=q18.test) (a:=2413) (b:=5773) (n:=3360) (m:=2097) rfl (Ladder.pair (f:=q18.test) (a:=2413) (b:=4093) (n:=1680) (m:=1680) rfl (Ladder.pair (f:=q18.test) (a:=2413) (b:=3253) (n:=840) (m:=840) rfl q18Page0 q18Page840) (Ladder.pair (f:=q18.test) (a:=4093) (b:=4933) (n:=840) (m:=840) rfl q18Page1680 q18Page2520)) (Ladder.pair (f:=q18.test) (a:=5773) (b:=7453) (n:=1680) (m:=417) rfl (Ladder.pair (f:=q18.test) (a:=5773) (b:=6613) (n:=840) (m:=840) rfl q18Page3360 q18Page4200) q18Page5040))

#print axioms q18Rows
end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
