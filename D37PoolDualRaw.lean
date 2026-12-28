module
public import D37PoolCoeffs
public import D37TwiceRaw

/-! Exact position costs for the first twenty bands. Later bands keep the
previous common-frequency prices. All multipliers are whole numbers. -/
@[expose] public section
namespace CollatzLocal.PoolDualRaw
open NoiseRaw
set_option maxRecDepth 16000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 20000

def dual (r : Nat) := AnchorRaw.slot 0xbe5d712000c80a916000d94d0af000fa7465a00105e427300124084f800131ea6230014ae59560015aa05cb00179da5d40019661764001a6dbfde001bb98eac001c0d9114001c4dcd53001e519b45001d943bf8001ebd7917001d118ffc001fd656e0 r
def price (r : Nat) := if r < 20 then AnchorRaw.slot 0x25de659b3026949e5b5027db0f0d1028edee8ff0299eedd260296c268f002a06f38dc028f33307f02a05361b402918ce78302793736390288c85ec3026e9c3804023f2f5d7d021454495a022ec126a101eb9cec0401e47db15f019e519c2e01ab689b41 r else TwiceRaw.price r
def sigma : Nat := 137897

def charge (l : Row) (r i : Nat) :=
  let d := PremiumRaw.start r + 1 - i
  let y := TwiceRaw.B l r i * dual r - TwiceRaw.A r * PoolRaw.V r d ^ 2
  if y = 0 then 10^12 else
    1 + (dual r * TwiceRaw.A r * PoolRaw.U r d ^ 2) / y

def spend (l : Row) (r : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => spend l r j + charge l r (TwiceRaw.idx r j)

def test (r : Nat) : Prop :=
  let l := recordAt set20 r
  0 < price r ∧ spend l r 61 < 10^11 ∧
    PremiumRaw.price r + spend l r 61 + 4*dual r ≤ price r + TwiceRaw.refund l r 61

instance (r : Nat) : Decidable (test r) := by unfold test; infer_instance

def early : Nat → Nat
  | 0 => 0
  | n+1 => early n + price n*(recordAt set20 n).cap

def variance : Nat := early 46 + (AnchorRaw.reserve set20 26 +
    (3446^2+885^2+400^2)*10^15)*10^6

theorem exact_variance : variance = 19015391487371327777902119128026 := by decide +kernel

theorem fit : early 46 + (AnchorRaw.reserve set20 26 +
    (3446^2+885^2+400^2)*10^15)*10^6 ≤ sigma^2 * 10^21 := by decide +kernel

private theorem partA : ∀ i < 10, test i := by decide +kernel
private theorem partB : ∀ i < 10, test (10+i) := by decide +kernel

theorem rates (r : Nat) (hr : r < 20) : test r := by
  by_cases h : r < 10
  · exact partA r h
  simpa only [Nat.add_sub_of_le (by omega : 10 ≤ r)] using partB (r-10) (by omega)

theorem positive (r : Nat) (hr : r < 46) : 0 < price r := by
  by_cases h : r < 20
  · exact (rates r h).1
  rw [price,ite_eq_right h]
  exact (TwiceRaw.rates r hr).1

#print axioms rates
#print axioms fit
#print axioms exact_variance
#print axioms positive
end CollatzLocal.PoolDualRaw
end
