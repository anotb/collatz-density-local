module

/-!
# Arithmetic records for a shifted numerator interval

An interior node stores the byte offset of its right subtree. Its left
subtree starts in the next byte. Byte zero omits a subtree and byte one
selects a first moment. The soundness proof applies to every byte string.
-/

@[expose] public section
namespace CollatzLocal.Fold.Header.Band

def coeff (d : Nat) : Nat → Nat × Nat
  | 0 => (0, 1)
  | i + 1 =>
    let a := coeff d i
    (a.1 + a.2, a.2 * (d - i) / (i + 1))

def tip (A B M X d P W c b : Nat) : Nat :=
  if A ≤ P ∧ P < B ∧ W % M = 0 ∧ P % M = X then
    c - (2 ^ d * b) / ((B - 1 - P) / W + 1)
  else 0

def descend (A B M X : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, d, _, P, W, c, b, s =>
    if s % 256 = 1 then tip A B M X d P W c b else 0
  | t + 1, d, r, P, W, c, b, s =>
    let a := s % 256
    if a = 0 then 0 else
    if a = 1 then tip A B M X d P W c b else
    let q := c * r / d
    let v := (b - q) / 2
    descend A B M X t (d - 1) r P W (c - q) (v + q) (s >>> 8) +
    descend A B M X t (d - 1) (r - 1) (P + W * 2 ^ (d - 1)) (3 * W)
      q v (s >>> (8 * a))

def test (A B M X t d r P W s n : Nat) : Bool :=
  let b := coeff d r
  decide (t ≤ d ∧ t ≤ r ∧ n ≤ descend A B M X t d r P W b.2 b.1 s)

inductive Checked (A B M X : Nat) : Nat → Nat → Nat → Nat → Nat → Prop
  | empty {d r P W : Nat} : Checked A B M X d r P W 0
  | leaf (t s : Nat) {d r P W n : Nat}
      (ok : test A B M X t d r P W s n = true) : Checked A B M X d r P W n
  | join {d r P W : Nat} (u v : Nat)
      (left : Checked A B M X d (r + 1) P W u)
      (right : Checked A B M X d r (P + W * 2 ^ d) (3 * W) v) :
      Checked A B M X (d + 1) (r + 1) P W (u + v)

end CollatzLocal.Fold.Header.Band
end
