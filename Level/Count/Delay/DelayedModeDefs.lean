module

public import Level.Count.Arc.ArcUpdate

/-!
# Signed convolution on a packed 64-entry row

Evaluate the degree-16 count polynomial at the packing radix. Ordinary
integer multiplication gives all 80 coefficients. Remove the offset on
the input, then restore a common offset before dropping 16 low bits.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Window
open Column Diagonal

namespace Mode

def factor (i : ℕ) : ℤ :=
  (1 + (B : ℤ)) ^ (16 - (i + 1)) * (1 - (B : ℤ)) ^ (i + 1)

def component (x : ℕ) (k : ℤ) : ℕ :=
  let input := (x : ℤ) - ((2 ^ 51 * copies B 64 : ℕ) : ℤ)
  let output := ((2 ^ 67 * copies B 80 : ℕ) : ℤ) + input * k
  drop 128 80 16 output.toNat

end Mode

def mode (X : Column.Pair ℕ) (i : ℕ) : ℕ :=
  let k := Mode.factor i
  let P := (⟨Mode.component X.x k, Mode.component X.y k⟩ : Column.Pair ℕ)
  (Column.magnitude 80 P + 2 * copies B 80) <<< 16

end CollatzLocal.Narrow.Delayed.Window
end
