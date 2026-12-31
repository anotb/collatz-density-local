module
public import D37DeltaBloomSet00Table
public import D37DeltaBloomSet01Table
public import D37DeltaBloomSet02Table
public import D37DeltaBloomSet03Table
public import D37DeltaBloomSet04Table
public import D37DeltaBloomSet05Table
public import D37DeltaBloomSet06Table
public import D37DeltaBloomSet07Table
public import D37DeltaBloomSet08Table
public import D37DeltaBloomSet09Table
public import D37DeltaBloomSet10Table
public import D37DeltaBloomSet11Table
public import D37DeltaBloomSet12Table
public import D37DeltaBloomSet13Table
public import D37DeltaBloomSet14Table
public import D37DeltaBloomSet15Table
public import D37DeltaBloomSet16Table
public import D37DeltaBloomSet17Table
public import D37DeltaBloomSet18Table

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

def shortTable (i : Nat) : Sprout.Book :=
  (if i < 9 then (if i < 4 then (if i < 2 then (if i < 1 then q00 else q01) else (if i < 3 then q02 else q03)) else (if i < 6 then (if i < 5 then q04 else q05) else (if i < 7 then q06 else (if i < 8 then q07 else q08)))) else (if i < 13 then (if i < 11 then (if i < 10 then q09 else q10) else (if i < 12 then q11 else q12)) else (if i < 15 then (if i < 14 then q13 else q14) else (if i < 16 then q15 else (if i < 17 then q16 else q17)))))
def series : Family := ⟨shortTable,q18,q18Point,5457⟩

#print axioms series
end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
