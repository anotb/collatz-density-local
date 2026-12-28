module
public import D37PoolBank

@[expose] public section
namespace CollatzLocal.PoolRaw
set_option maxRecDepth 22000
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 500000

theorem row14 : Good 14 := by decide +kernel

#print axioms row14
end CollatzLocal.PoolRaw
end
