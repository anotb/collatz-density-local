module

public import Level.Five.SwapPriceRow

/-!
# Screening small depths on a sparse angular grid

The angular cell has both endpoints included. A positive numerator must
lie in the resulting integer interval and in a prescribed residue class.
Only the first member of that class can require correction for a factor
of three, since the spacing is a power of two.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Crate

/-- The upper endpoint is at most 2⁻ʳ when the cell lies in the unit
interval. A centered trial also gives the required bound at r = 0. -/
def bits (i l : ℕ) : ℕ := if i = 0 then l else l - (Nat.log2 i + 1)

/-- Both alternatives on the numerator force a lower bound on the depth. -/
def first (u i l : ℕ) : ℕ :=
  max 22 (min (4 * (270 + u) / 9 - 45) ((200 * (u + bits i l + 7) + 316) / 317))

def ceilDiv (x y : ℕ) : ℕ := (x + y - 1) / y

/-- Round lo + z up to the next multiple of m, then remove z. -/
def candidate (lo z m : ℕ) : ℕ :=
  let x := ceilDiv (lo + z) m * m - z
  if x % 3 = 0 then x + m else x

def clear (u i l h b d : ℕ) : Bool :=
  let p := 3 ^ d
  let D := 2 ^ (u + l)
  let lo := max (if 4 * (270 + u) < 9 * (d + 46) then 1 else 128) (ceilDiv (i * p) D)
  let hi := (i + 1) * p / D
  decide (hi < lo ∨ hi < candidate lo (b * p) (2 ^ h))

/-- Reject every depth below k still compatible with the initial bounds. -/
def check (u i l h b k : ℕ) : Bool :=
  let start := first u i l
  Five.Swap.checkRange (clear u i l h b) start (min k 146 - start)

def Check (u i l h b k : ℕ) : Prop := check u i l h b k = true

instance (u i l h b k : ℕ) : Decidable (Check u i l h b k) := by
  unfold Check
  infer_instance

end CollatzLocal.Narrow.Crate
end
