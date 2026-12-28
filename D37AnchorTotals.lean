module
public import D37AnchorRaw
public import D37NoiseRawJoin

/-! Actual integer charges, including a larger allowance for the last
pair. The loss budget is joint over the seven bands. -/
@[expose] public section
namespace CollatzLocal.AnchorRaw
open NoiseRaw
set_option maxRecDepth 28000
set_option maxHeartbeats 45000000
set_option exponentiation.threshold 10000

def rate (r : Nat) := if r < 65 then 1000 else offers (r-65)
def reserve (xs : List Row) : Nat → Nat
  | 0 => 0
  | n+1 => reserve xs n + rate (46+n)*(recordAt xs (46+n)).cap

def limit (xs : List Row) (y goal : Nat) :=
  y + reserve xs 26 + (3446^2+885^2+400^2)*10^15 ≤ goal^2*10^15

def high (xs : List Row) (r : Nat) :=
  tally (recordAt xs (65+r)) r 1392 ≤ offers r * 10^6
instance (xs : List Row) (r : Nat) : Decidable (high xs r) := by unfold high; infer_instance

theorem prices20 : ∀ r < 7, high set20 r := by decide +kernel
theorem prices21 : ∀ r < 7, high set21 r := by decide +kernel

def budget (j : Nat) := if j = 20 then 2620687494129223479442350 else 4490987841557135876598590
theorem limited20 : limit set20 (budget 20) 72897 := by unfold limit; decide +kernel
theorem limited21 : limit set21 (budget 21) 86561 := by unfold limit; decide +kernel

#print axioms prices20
#print axioms prices21
#print axioms limited20
#print axioms limited21
end CollatzLocal.AnchorRaw
end
