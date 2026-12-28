module
public import D37NoiseRawTotal

/-! The multiplication tables use exact natural-number inequalities. -/
@[expose] public section
namespace CollatzLocal.SlideRaw
open NoiseRaw
set_option exponentiation.threshold 5000
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

def prices : Nat := 0x5198c00000540b6000005690d000005929b000005bd67000005e97c00000616e400000645a800000675d3000006a771000006da8b0000070f2e00000745650000077d3c000007b6c1000007f1ff0000082f040000086dde000008ae9a000008f14800000935f50000097cb2000009c58f00000a109b00000a5de700000aad8500000aff8600000b53fe00000baafd00000c049a00000c60e600000cbff700000d21e200000d86bd00000dee9f00000e599f00000ec7d400000f395800000fae4400001026b1000010a2bc000011227f000011a6170000122da2000012b93e000013490a000013dd2600001475b400001512d6000015b4ae0000165b610000170715000017b7ef0000186e1800001929b7000019eaf700001ab20400001b7f0900001c523500001d2bb600001e0bbe00001ef27f00001fe02c000020d4fa000021d120000022d4d7000023e058000024f3e00000260fac00002733fb000028610f000029972c00002ad69600002c1f9600002d727400002ecf7c00003036fd000031a94700003326ad000034af850000364425000037e4e8000039922d00003b4c5200003d13bb00003ee8cd000040cbf2000042bd95000044be27000046ce18000048ede100004b1df900004d5ee000004fb114000052151d0000548b8100005ae2c5000061b3c700006907a900006e42ca000073b4a400007999f700007fbec4000086637c00008d51a6000094cde400009c9eef0000a50e250000addf180000b760790000c152520000cc09510000d741910000e356730000efffb60000fda03d00010beaed00011b199900012b6e3400013c937b00014f031e00016261a400017733d200018d17570001a49d590001bd5bfa0001d7f2350001f3eddc000211fd5e000231a564000253a5a600027778b400029df1970002c67fc50002f1a55f00031ff928000350d7e10003854f640003bcae4d0003f81f1c000436e0d700047a3e160004c164b300050dc33d00055e74a40005b50fc90006109ac2000672d9ae0006dabba600074a37900007c0232900083dc370000910754e0009f98f8b000afba7f9000c19a901000d56dddd000eb700d800103e4c000011f18cb30013d63ab10015f2936000184dba28001aefdf12001de26cff0022e3fa28002a6132d50032970156003eed1627004eded6250062414d5800805e2e6d00a9c2949200dd08364c01252b26c1019ddbed0c02540be400

def token (d : Nat) := (prices >>> (40 * min 176 d)) % 2^40

def depth (r k : Nat) : Nat :=
  if r = 61 then ([97, 109, 121, 129, 141, 157, 164, 176] : List Nat)[k]?.getD 0
  else if r = 60 then ([124, 136, 148, 157, 169, 176, 176, 176] : List Nat)[k]?.getD 0
  else 176

def ceiling (r : Nat) := if r=61 then 756 else 840

def total (r d : Nat) :=
  token (min d (depth r 0)) + token (min d (depth r 1)) +
  token (min d (depth r 2)) + token (min d (depth r 3)) +
  token (min d (depth r 4)) + token (min d (depth r 5)) +
  token (min d (depth r 6)) + token (min d (depth r 7))

def low (c a b : Nat) := 8000*a + 2*c*b + min (8000*a) (c*b)
def cost (r d a b : Nat) :=
  let c := ceiling r
  let q := low c a b
  if q = 0 then 10^9+1 else
    1 + (total r d ^ 2 * 2^80 * c^2 * 10^9) / ((8*10^10)^2 * 500 * q)
def piece (m r : Nat) (row : Row) (i : Nat) :=
  cost r (m+1-i) ((row.offsets >>> (160*i)) % 2^160)
    ((row.slopes >>> (160*(1391-i))) % 2^160)
def tally (m r : Nat) (row : Row) : Nat → Nat
  | 0 => 0
  | i+1 => tally m r row i + piece m r row i

def left (r : Nat) := ([800, 820, 840, 858, 876, 894, 916, 940, 964, 988, 1015, 1045, 1075, 1105, 1135, 1165] : List Nat)[r-46]?.getD 0

def Test (xs : List Row) (r : Nat) : Prop :=
  tally (left r) r (recordAt xs r) 1392 ≤ 10^9
instance (xs : List Row) (r : Nat) : Decidable (Test xs r) := by unfold Test; infer_instance

theorem decreasing : ∀ d < 176, token (d+1) ≤ token d := by decide +kernel

#print axioms decreasing
end CollatzLocal.SlideRaw
end
