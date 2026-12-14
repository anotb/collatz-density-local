module

public import Level.Count.Base.GateBatchBasic

/-!
# Checking fixed ternary classes in parallel

Each base-2^64 field holds one witness.  A comparison with the multiples
of sixteen selects the residue of a power of 2.  Four conditional shifts
put back its low exponent bits.  The checker then verifies a single
integer equality with bounded quotient digits.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Compact.Lane
open CollatzLocal.Batch

def above (n x t : Nat) : Nat :=
  ((x + (high - t) * repeatOnes n) &&& mask n) / high

def coarse (n q x : Nat) : Nat → Nat
  | 0 => 0
  | j+1 =>
    coarse n q x j + (2 ^ (16 * j) % q) *
      (above n x (16 * j) - above n x (16 * (j+1)))

def bit (n x b : Nat) : Nat :=
  (x &&& (2 ^ b * repeatOnes n)) / 2 ^ b

def expand (n q m x : Nat) : Nat → Nat
  | 0 => coarse n q x m
  | b+1 =>
    let y := expand n q m x b
    y + (2 ^ (2 ^ b) - 1) * (y &&& ((base - 1) * bit n x b))

def value (n q m : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => expand n q m x 4 + 3 * value n q m xs

def valid (n : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | top, x :: xs =>
    decide (x < bound n) && decide (x &&& mask n = 0) &&
    decide ((top + mask n - (x + repeatOnes n)) &&& mask n = mask n) &&
    valid n x xs

def unpack (n w : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | r+1, z =>
    (z &&& ((2 ^ w - 1) * repeatOnes n)) :: unpack n w r (z >>> w)

def ramp (n : Nat) : Nat :=
  (n * bound n - base * repeatOnes n) / (base - 1)

def targets (n k s : Nat) : Nat :=
  repeatOnes n + 3 ^ k * (s * repeatOnes n + ramp n)

def limit (r : Nat) : Nat := 2 ^ (13 + 2 * r) - 1

def check (D r k s n z : Nat) : Bool :=
  let q := 3 ^ (k + 13)
  let xs := unpack n (64 / r) r z
  let y := value n q ((D + 15) / 16) xs
  let t := targets n k s
  let c := ((y - t) / q) &&& (limit r * repeatOnes n)
  decide (D ≤ 1024 ∧ 0 < k ∧ k ≤ 11 ∧ s + n ≤ 3 ^ 13 ∧
    3 ^ r * (q * 32768) < base ∧ q * (limit r + 1) < base) &&
    valid n (D * repeatOnes n) xs && decide (y = t + q * c)

inductive Cover (D r k : Nat) : Nat → Nat → Prop
  | packet {s n : Nat} (z : Nat) (h : check D r k s n z = true) : Cover D r k s n
  | join {s n m : Nat} (l : Cover D r k s n) (u : Cover D r k (s+n) m) :
      Cover D r k s (n+m)

end CollatzLocal.Narrow.Compact.Lane
end
