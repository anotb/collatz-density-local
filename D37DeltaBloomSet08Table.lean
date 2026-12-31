module
public import D37DeltaBloomShortCards
public import D37DeltaBloomSet08Roots
public import D37DeltaBloomSet08Link0
public import D37DeltaBloomSet08Link576
public import D37DeltaBloomSet08Link1152
public import D37DeltaBloomSet08Link1728
public import D37DeltaBloomSet08Link2304
public import D37DeltaBloomSet08Link2880
public import D37DeltaBloomSet08Link3456
public import D37DeltaBloomSet08Link4032
public import D37DeltaBloomSet08Link4608

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

def q08Link (x : Nat) :=
  if x < 1612 then q08Old x else
  let i := x-1612
  let q := i/576
  (if q < 4 then (if q < 2 then (if q < 1 then q08Ref0 (i-0) else q08Ref576 (i-576)) else (if q < 3 then q08Ref1152 (i-1152) else q08Ref1728 (i-1728))) else (if q < 6 then (if q < 5 then q08Ref2304 (i-2304) else q08Ref2880 (i-2880)) else (if q < 7 then q08Ref3456 (i-3456) else (if q < 8 then q08Ref4032 (i-4032) else q08Ref4608 (i-4608)))))
def q08 : Sprout.Book := ⟨q08Cell,q08Link,shortForms,76,1612,5021⟩

#print axioms q08
end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
