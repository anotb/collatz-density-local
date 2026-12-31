module
public import D37DeltaBloomLongCards
public import D37DeltaBloomSet18Roots
public import D37DeltaBloomSet18Link0
public import D37DeltaBloomSet18Link384
public import D37DeltaBloomSet18Link768
public import D37DeltaBloomSet18Link1152
public import D37DeltaBloomSet18Link1536
public import D37DeltaBloomSet18Link1920
public import D37DeltaBloomSet18Link2304
public import D37DeltaBloomSet18Link2688
public import D37DeltaBloomSet18Link3072
public import D37DeltaBloomSet18Link3456
public import D37DeltaBloomSet18Link3840
public import D37DeltaBloomSet18Link4224
public import D37DeltaBloomSet18Link4608
public import D37DeltaBloomSet18Link4992
public import D37DeltaBloomSet18Link5376

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

def q18Link (x : Nat) :=
  let i := x-2413
  let q := i/384
  (if q < 7 then (if q < 3 then (if q < 1 then q18Ref0 (i-0) else (if q < 2 then q18Ref384 (i-384) else q18Ref768 (i-768))) else (if q < 5 then (if q < 4 then q18Ref1152 (i-1152) else q18Ref1536 (i-1536)) else (if q < 6 then q18Ref1920 (i-1920) else q18Ref2304 (i-2304)))) else (if q < 11 then (if q < 9 then (if q < 8 then q18Ref2688 (i-2688) else q18Ref3072 (i-3072)) else (if q < 10 then q18Ref3456 (i-3456) else q18Ref3840 (i-3840))) else (if q < 13 then (if q < 12 then q18Ref4224 (i-4224) else q18Ref4608 (i-4608)) else (if q < 14 then q18Ref4992 (i-4992) else q18Ref5376 (i-5376)))))
def q18 : Flower.Book := ⟨q18Cell,q18Link,longForms,69,2413⟩

#print axioms q18
end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
