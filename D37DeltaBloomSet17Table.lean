module
public import D37DeltaBloomShortCards
public import D37DeltaBloomSet17Roots
public import D37DeltaBloomSet17Link0
public import D37DeltaBloomSet17Link576
public import D37DeltaBloomSet17Link1152
public import D37DeltaBloomSet17Link1728
public import D37DeltaBloomSet17Link2304
public import D37DeltaBloomSet17Link2880
public import D37DeltaBloomSet17Link3456
public import D37DeltaBloomSet17Link4032
public import D37DeltaBloomSet17Link4608
public import D37DeltaBloomSet17Link5184

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

def q17Link (x : Nat) :=
  if x < 1334 then q17Old x else
  let i := x-1334
  let q := i/576
  (if q < 5 then (if q < 2 then (if q < 1 then q17Ref0 (i-0) else q17Ref576 (i-576)) else (if q < 3 then q17Ref1152 (i-1152) else (if q < 4 then q17Ref1728 (i-1728) else q17Ref2304 (i-2304)))) else (if q < 7 then (if q < 6 then q17Ref2880 (i-2880) else q17Ref3456 (i-3456)) else (if q < 8 then q17Ref4032 (i-4032) else (if q < 9 then q17Ref4608 (i-4608) else q17Ref5184 (i-5184)))))
def q17 : Sprout.Book := ⟨q17Cell,q17Link,shortForms,76,1334,5734⟩

#print axioms q17
end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
