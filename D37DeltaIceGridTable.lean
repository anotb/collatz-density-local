module
public import D37DeltaIceGridSlice0
public import D37DeltaIceGridSlice3072
public import D37DeltaIceGridSlice6144
public import D37DeltaIceGridSlice9216
public import D37DeltaIceGridSlice12288
public import D37DeltaIceGridSlice15360
public import D37DeltaIceGridSlice18432
public import D37DeltaIceGridSlice21504
public import D37DeltaIceGridSlice24576

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Grid5
set_option maxHeartbeats 18000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

def table (i : Nat) : Nat :=
  let q := i/3072
  (if q < 4 then (if q < 2 then (if q < 1 then slice0 (i-0) else slice3072 (i-3072)) else (if q < 3 then slice6144 (i-6144) else slice9216 (i-9216))) else (if q < 6 then (if q < 5 then slice12288 (i-12288) else slice15360 (i-15360)) else (if q < 7 then slice18432 (i-18432) else (if q < 8 then slice21504 (i-21504) else slice24576 (i-24576)))))
def cert (m k c : Nat) := m ≤ 960 ∧ k ≤ 27 ∧ scale*c ≤ 512*get table m k
instance (m k c : Nat) : Decidable (cert m k c) := by unfold cert; infer_instance

#print axioms table
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Grid5
end
