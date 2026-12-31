module

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Hail
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option exponentiation.threshold 170000
theorem scale : (1000000-700000:Nat)^65536 * 2^113833 ≤ 1000000^65536 := by
  rw [show (113833:Nat)=56916+56917 by decide, Nat.pow_add]
  decide +kernel

#print axioms scale
end CollatzLocal.Narrow.DensityRoute.Port.Hail
end
