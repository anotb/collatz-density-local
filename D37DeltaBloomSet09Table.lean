module
public import D37DeltaBloomShortCards
public import D37DeltaBloomSet09Roots
public import D37DeltaBloomSet09Link0
public import D37DeltaBloomSet09Link576
public import D37DeltaBloomSet09Link1152
public import D37DeltaBloomSet09Link1728
public import D37DeltaBloomSet09Link2304
public import D37DeltaBloomSet09Link2880
public import D37DeltaBloomSet09Link3456
public import D37DeltaBloomSet09Link4032
public import D37DeltaBloomSet09Link4608
public import D37DeltaBloomSet09Link5184

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

def q09Link (x : Nat) :=
  if x < 1569 then q09Old x else
  let i := x-1569
  let q := i/576
  (if q < 5 then (if q < 2 then (if q < 1 then q09Ref0 (i-0) else q09Ref576 (i-576)) else (if q < 3 then q09Ref1152 (i-1152) else (if q < 4 then q09Ref1728 (i-1728) else q09Ref2304 (i-2304)))) else (if q < 7 then (if q < 6 then q09Ref2880 (i-2880) else q09Ref3456 (i-3456)) else (if q < 8 then q09Ref4032 (i-4032) else (if q < 9 then q09Ref4608 (i-4608) else q09Ref5184 (i-5184)))))
def q09 : Sprout.Book := ⟨q09Cell,q09Link,shortForms,76,1569,5241⟩

#print axioms q09
end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
