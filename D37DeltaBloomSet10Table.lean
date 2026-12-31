module
public import D37DeltaBloomShortCards
public import D37DeltaBloomSet10Roots
public import D37DeltaBloomSet10Link0
public import D37DeltaBloomSet10Link576
public import D37DeltaBloomSet10Link1152
public import D37DeltaBloomSet10Link1728
public import D37DeltaBloomSet10Link2304
public import D37DeltaBloomSet10Link2880
public import D37DeltaBloomSet10Link3456
public import D37DeltaBloomSet10Link4032
public import D37DeltaBloomSet10Link4608
public import D37DeltaBloomSet10Link5184

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

def q10Link (x : Nat) :=
  if x < 1523 then q10Old x else
  let i := x-1523
  let q := i/576
  (if q < 5 then (if q < 2 then (if q < 1 then q10Ref0 (i-0) else q10Ref576 (i-576)) else (if q < 3 then q10Ref1152 (i-1152) else (if q < 4 then q10Ref1728 (i-1728) else q10Ref2304 (i-2304)))) else (if q < 7 then (if q < 6 then q10Ref2880 (i-2880) else q10Ref3456 (i-3456)) else (if q < 8 then q10Ref4032 (i-4032) else (if q < 9 then q10Ref4608 (i-4608) else q10Ref5184 (i-5184)))))
def q10 : Sprout.Book := ⟨q10Cell,q10Link,shortForms,76,1523,5407⟩

#print axioms q10
end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
