module

public import Level.Five.GateNarrowTreeBits

/-!
# A finite certificate for the six-sevenths estimate

The three constants, divided by 2^28, are the rounded-down powers
of 1/4, 3/4 and 3/2 at exponent 6/7. The credit measures spare halvings.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Rise

def row (w : Nat → Nat → Nat) (c i : Nat) : Prop :=
  268435456 * w c (3*i) ≤
    81806621 * w (min 13 (c+2)) (12*i+1) ∧
  268435456 * w c (3*i+1) ≤
    81806621 * w (min 13 (c+2)) (12*i+5) +
    (if c = 0 then 0 else 209772972 * w c (4*i+1)) ∧
  268435456 * w c (3*i+2) ≤
    81806621 * w (min 13 (c+2)) (12*i+9) +
    (if c = 0 then 0 else 379992691 * w (c-1) (2*i+1))

structure Table (w : Nat → Nat → Nat) : Prop where
  tip : 0 < w 1 5
  bound : ∀ c i, c ≤ 13 → w c i ≤ 64 * w 1 5
  rows : ∀ c i, c ≤ 13 → row w c i

def Certificate : Prop := ∃ w, Table w

theorem prices :
    (81806621 : Nat)^7 * 4^6 ≤ 268435456^7 ∧
    (209772972 : Nat)^7 * 4^6 ≤ 268435456^7 * 3^6 ∧
    (379992691 : Nat)^7 * 2^6 ≤ 268435456^7 * 3^6 := by
  decide +kernel

#print axioms prices

end CollatzLocal.Narrow.Rise
end
