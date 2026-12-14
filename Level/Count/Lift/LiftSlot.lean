module

public import Level.Count.Lift.LiftBlock

/-! Integer numerators with a separate halving charge for every row. -/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay

open CollatzPosDens.Level.FixedTime CollatzLocal.Fold

/-- A numerator using only positions at or above the release of its slot. -/
def Slot (r x y D L H : ℕ) : Prop :=
  H + 3 ^ r * y ≡ 2 ^ D * x [MOD 3 ^ (r + 1)] ∧
    ∃ (b : ℕ) (w : BWord), w.length + b = D ∧ w.length ≤ L ∧ ones w = r ∧
      2 ^ b * numerator w = H

variable {r i z x y y' D L H A : ℕ}

/-- The slot labels retain multiplicity. -/
inductive Readings (r x y D : ℕ) (cost : ℕ → ℕ) : List ℕ → ℕ → Prop
  | nil : Readings r x y D cost [] 0
  | cons {j slots H t} (h : Slot r x y D (cost j) H)
      (hs : Readings r x y D cost slots t) :
      Readings r x y D cost (j :: slots) (H + t)

variable {cost digit : ℕ → ℕ} {slots slots' : List ℕ} {H' : ℕ}

theorem Readings.append (h : Readings r x y D cost slots H)
    (h' : Readings r x y D cost slots' H') :
    Readings r x y D cost (slots ++ slots') (H + H') := by
  induction h with
  | nil => simpa using h'
  | cons h _ ih =>
    rw [List.cons_append, add_assoc]
    exact .cons h ih

end CollatzLocal.Narrow.LiftReplay
end
