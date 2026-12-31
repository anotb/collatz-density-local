module
public import D37DeltaBloomShortCards
public import D37DeltaBloomSet16Roots
public import D37DeltaBloomSet16Link0
public import D37DeltaBloomSet16Link576
public import D37DeltaBloomSet16Link1152
public import D37DeltaBloomSet16Link1728
public import D37DeltaBloomSet16Link2304
public import D37DeltaBloomSet16Link2880
public import D37DeltaBloomSet16Link3456
public import D37DeltaBloomSet16Link4032
public import D37DeltaBloomSet16Link4608
public import D37DeltaBloomSet16Link5184

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

def q16Link (x : Nat) :=
  if x < 1354 then q16Old x else
  let i := x-1354
  let q := i/576
  (if q < 5 then (if q < 2 then (if q < 1 then q16Ref0 (i-0) else q16Ref576 (i-576)) else (if q < 3 then q16Ref1152 (i-1152) else (if q < 4 then q16Ref1728 (i-1728) else q16Ref2304 (i-2304)))) else (if q < 7 then (if q < 6 then q16Ref2880 (i-2880) else q16Ref3456 (i-3456)) else (if q < 8 then q16Ref4032 (i-4032) else (if q < 9 then q16Ref4608 (i-4608) else q16Ref5184 (i-5184)))))
def q16 : Sprout.Book := ⟨q16Cell,q16Link,shortForms,76,1354,5717⟩

#print axioms q16
end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
