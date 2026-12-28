module
public import D37LadderCore

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Ladder
set_option maxHeartbeats 18000000
set_option maxRecDepth 12288
set_option exponentiation.threshold 500000

def widths (i : Nat) := (0x20005780efb28ec76c1318343081810a022004d00c001e0058011003800c002c00a >>> (14*i)) % 16384
def shares (i : Nat) := (0x2a82b29df729389289eb27b4726c4d2556d22b9a1f2451b16116cbf118db0d77d09b4306a6f041fe02ae5011d9 >>> (20*i)) % 1048576

theorem terminal : widths 18 = 8192 := by decide +kernel

#print axioms terminal
end CollatzLocal.Narrow.DensityRoute.Port.Ladder
end
