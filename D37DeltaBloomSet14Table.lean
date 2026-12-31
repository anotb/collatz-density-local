module
public import D37DeltaBloomShortCards
public import D37DeltaBloomSet14Roots
public import D37DeltaBloomSet14Link0
public import D37DeltaBloomSet14Link576
public import D37DeltaBloomSet14Link1152
public import D37DeltaBloomSet14Link1728
public import D37DeltaBloomSet14Link2304
public import D37DeltaBloomSet14Link2880
public import D37DeltaBloomSet14Link3456
public import D37DeltaBloomSet14Link4032
public import D37DeltaBloomSet14Link4608
public import D37DeltaBloomSet14Link5184

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

def q14Link (x : Nat) :=
  if x < 1396 then q14Old x else
  let i := x-1396
  let q := i/576
  (if q < 5 then (if q < 2 then (if q < 1 then q14Ref0 (i-0) else q14Ref576 (i-576)) else (if q < 3 then q14Ref1152 (i-1152) else (if q < 4 then q14Ref1728 (i-1728) else q14Ref2304 (i-2304)))) else (if q < 7 then (if q < 6 then q14Ref2880 (i-2880) else q14Ref3456 (i-3456)) else (if q < 8 then q14Ref4032 (i-4032) else (if q < 9 then q14Ref4608 (i-4608) else q14Ref5184 (i-5184)))))
def q14 : Sprout.Book := ⟨q14Cell,q14Link,shortForms,76,1396,5620⟩

#print axioms q14
end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
