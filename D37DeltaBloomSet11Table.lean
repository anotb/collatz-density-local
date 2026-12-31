module
public import D37DeltaBloomShortCards
public import D37DeltaBloomSet11Roots
public import D37DeltaBloomSet11Link0
public import D37DeltaBloomSet11Link576
public import D37DeltaBloomSet11Link1152
public import D37DeltaBloomSet11Link1728
public import D37DeltaBloomSet11Link2304
public import D37DeltaBloomSet11Link2880
public import D37DeltaBloomSet11Link3456
public import D37DeltaBloomSet11Link4032
public import D37DeltaBloomSet11Link4608
public import D37DeltaBloomSet11Link5184

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

def q11Link (x : Nat) :=
  if x < 1491 then q11Old x else
  let i := x-1491
  let q := i/576
  (if q < 5 then (if q < 2 then (if q < 1 then q11Ref0 (i-0) else q11Ref576 (i-576)) else (if q < 3 then q11Ref1152 (i-1152) else (if q < 4 then q11Ref1728 (i-1728) else q11Ref2304 (i-2304)))) else (if q < 7 then (if q < 6 then q11Ref2880 (i-2880) else q11Ref3456 (i-3456)) else (if q < 8 then q11Ref4032 (i-4032) else (if q < 9 then q11Ref4608 (i-4608) else q11Ref5184 (i-5184)))))
def q11 : Sprout.Book := ⟨q11Cell,q11Link,shortForms,76,1491,5508⟩

#print axioms q11
end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
