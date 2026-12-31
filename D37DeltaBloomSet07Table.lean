module
public import D37DeltaBloomShortCards
public import D37DeltaBloomSet07Roots
public import D37DeltaBloomSet07Link0
public import D37DeltaBloomSet07Link576
public import D37DeltaBloomSet07Link1152
public import D37DeltaBloomSet07Link1728
public import D37DeltaBloomSet07Link2304
public import D37DeltaBloomSet07Link2880
public import D37DeltaBloomSet07Link3456
public import D37DeltaBloomSet07Link4032
public import D37DeltaBloomSet07Link4608

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

def q07Link (x : Nat) :=
  if x < 1594 then q07Old x else
  let i := x-1594
  let q := i/576
  (if q < 4 then (if q < 2 then (if q < 1 then q07Ref0 (i-0) else q07Ref576 (i-576)) else (if q < 3 then q07Ref1152 (i-1152) else q07Ref1728 (i-1728))) else (if q < 6 then (if q < 5 then q07Ref2304 (i-2304) else q07Ref2880 (i-2880)) else (if q < 7 then q07Ref3456 (i-3456) else (if q < 8 then q07Ref4032 (i-4032) else q07Ref4608 (i-4608)))))
def q07 : Sprout.Book := ⟨q07Cell,q07Link,shortForms,76,1594,4806⟩

#print axioms q07
end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
