module

/-! A finite parity certificate on natural numbers. Each 64-bit digit stores one state.
The tests use only the arithmetic primitives of the Lean kernel. -/

@[expose] public section
namespace CollatzLocal.Batch

def base : Nat := 18446744073709551616

def high : Nat := 9223372036854775808

def bound (n : Nat) : Nat := 1 <<< (64 * n)

def repeatOnes (n : Nat) : Nat := (bound n - 1) / (base - 1)

def mask (n : Nat) := high * repeatOnes n

def low (R X : Nat) := X &&& R

def move (X P : Nat) := (X + P) / 2 + (X &&& ((base - 1) * P))

def update (R G P : Nat) := G + 43 * P - 27 * R

def countBits (Y : Nat) := Y / high % (base - 1)

def run (R M : Nat) : Nat → Nat → Nat → Nat → Option Nat
  | 0, _, _, L => some (countBits L)
  | t + 1, X, G, L =>
    if X &&& M = 0 then
      let P := low R X
      let G' := update R G P
      run R M t (move X P) G' (L &&& G')
    else none

def scan (n t X : Nat) :=
  let R := repeatOnes n
  let M := high * R
  run R M t X ((high - 1) * R) M

def follows (n c X : Nat) := X / base + c * bound (n - 1)
def ordered (n a c X : Nat) : Prop :=
  X < bound n ∧ a ≤ X % base ∧ X &&& mask n = 0 ∧
    (follows n c X + mask n - (X + repeatOnes n)) &&& mask n = mask n

instance (n a c X : Nat) : Decidable (ordered n a c X) := by
  unfold ordered
  infer_instance

def lifts (t n X M : Nat) : Nat → Nat → Option Nat
  | _, 0 => some 0
  | y, q + 1 =>
    match scan n t (X + (M * y) * repeatOnes n) with
    | none => none
    | some u =>
      match lifts t n X M (y + 1) q with
      | none => none
      | some v => some (u + v)

end CollatzLocal.Batch
end
