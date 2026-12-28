module
public import D37PoolBank

@[expose] public section
namespace CollatzLocal.PoolRaw
set_option maxRecDepth 22000
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 500000

theorem row6 : Good 6 := by decide +kernel

#print axioms row6
end CollatzLocal.PoolRaw
end
