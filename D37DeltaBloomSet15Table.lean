module
public import D37DeltaBloomShortCards
public import D37DeltaBloomSet15Roots
public import D37DeltaBloomSet15Link0
public import D37DeltaBloomSet15Link576
public import D37DeltaBloomSet15Link1152
public import D37DeltaBloomSet15Link1728
public import D37DeltaBloomSet15Link2304
public import D37DeltaBloomSet15Link2880
public import D37DeltaBloomSet15Link3456
public import D37DeltaBloomSet15Link4032
public import D37DeltaBloomSet15Link4608
public import D37DeltaBloomSet15Link5184

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

def q15Link (x : Nat) :=
  if x < 1378 then q15Old x else
  let i := x-1378
  let q := i/576
  (if q < 5 then (if q < 2 then (if q < 1 then q15Ref0 (i-0) else q15Ref576 (i-576)) else (if q < 3 then q15Ref1152 (i-1152) else (if q < 4 then q15Ref1728 (i-1728) else q15Ref2304 (i-2304)))) else (if q < 7 then (if q < 6 then q15Ref2880 (i-2880) else q15Ref3456 (i-3456)) else (if q < 8 then q15Ref4032 (i-4032) else (if q < 9 then q15Ref4608 (i-4608) else q15Ref5184 (i-5184)))))
def q15 : Sprout.Book := ⟨q15Cell,q15Link,shortForms,76,1378,5668⟩

#print axioms q15
end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
