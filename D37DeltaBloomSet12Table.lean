module
public import D37DeltaBloomShortCards
public import D37DeltaBloomSet12Roots
public import D37DeltaBloomSet12Link0
public import D37DeltaBloomSet12Link576
public import D37DeltaBloomSet12Link1152
public import D37DeltaBloomSet12Link1728
public import D37DeltaBloomSet12Link2304
public import D37DeltaBloomSet12Link2880
public import D37DeltaBloomSet12Link3456
public import D37DeltaBloomSet12Link4032
public import D37DeltaBloomSet12Link4608
public import D37DeltaBloomSet12Link5184

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

def q12Link (x : Nat) :=
  if x < 1433 then q12Old x else
  let i := x-1433
  let q := i/576
  (if q < 5 then (if q < 2 then (if q < 1 then q12Ref0 (i-0) else q12Ref576 (i-576)) else (if q < 3 then q12Ref1152 (i-1152) else (if q < 4 then q12Ref1728 (i-1728) else q12Ref2304 (i-2304)))) else (if q < 7 then (if q < 6 then q12Ref2880 (i-2880) else q12Ref3456 (i-3456)) else (if q < 8 then q12Ref4032 (i-4032) else (if q < 9 then q12Ref4608 (i-4608) else q12Ref5184 (i-5184)))))
def q12 : Sprout.Book := ⟨q12Cell,q12Link,shortForms,76,1433,5550⟩

#print axioms q12
end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
