module
public import D37DeltaBloomShortCards
public import D37DeltaBloomSet13Roots
public import D37DeltaBloomSet13Link0
public import D37DeltaBloomSet13Link576
public import D37DeltaBloomSet13Link1152
public import D37DeltaBloomSet13Link1728
public import D37DeltaBloomSet13Link2304
public import D37DeltaBloomSet13Link2880
public import D37DeltaBloomSet13Link3456
public import D37DeltaBloomSet13Link4032
public import D37DeltaBloomSet13Link4608
public import D37DeltaBloomSet13Link5184

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

def q13Link (x : Nat) :=
  if x < 1417 then q13Old x else
  let i := x-1417
  let q := i/576
  (if q < 5 then (if q < 2 then (if q < 1 then q13Ref0 (i-0) else q13Ref576 (i-576)) else (if q < 3 then q13Ref1152 (i-1152) else (if q < 4 then q13Ref1728 (i-1728) else q13Ref2304 (i-2304)))) else (if q < 7 then (if q < 6 then q13Ref2880 (i-2880) else q13Ref3456 (i-3456)) else (if q < 8 then q13Ref4032 (i-4032) else (if q < 9 then q13Ref4608 (i-4608) else q13Ref5184 (i-5184)))))
def q13 : Sprout.Book := ⟨q13Cell,q13Link,shortForms,76,1417,5578⟩

#print axioms q13
end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
