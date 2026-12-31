module
public import D37DeltaBloomSet18Data
public import D37DeltaBloomSet18Point0
public import D37DeltaBloomSet18Point512
public import D37DeltaBloomSet18Point1024
public import D37DeltaBloomSet18Point1536
public import D37DeltaBloomSet18Point2048

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

def q18Point (x : Nat) :=
  let q := x/512
  (if q < 2 then (if q < 1 then q18Point0 (x-0) else q18Point512 (x-512)) else (if q < 3 then q18Point1024 (x-1024) else (if q < 4 then q18Point1536 (x-1536) else q18Point2048 (x-2048))))

#print axioms q18Point
end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
