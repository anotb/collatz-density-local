module

/-!
# Gap witnesses for an arbitrary class of numerator residues

Each packet is checked using only primitives on natural numbers. Its
interpretation as a list of legal words is proved in the soundness module.
-/

@[expose] public section
namespace CollatzLocal.Fold.Header.Cusp

/-- Little-endian fields give the zero runs after the last, penultimate,
and earlier marks. Only one shift is needed per mark. -/
def gaps (w : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | r+1, z =>
    Nat.shiftLeft (Nat.add (3 ^ r) (Nat.mul 2 (gaps w r (Nat.shiftRight z w))))
      (Nat.land z (Nat.sub (Nat.shiftLeft 1 w) 1))

def scan (w r b q step : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n+1, x, z =>
    let v := gaps w r z
    Nat.blt v b && Nat.beq (Nat.mod v q) x &&
      scan w r b q step n (Nat.add x step) (Nat.shiftRight z (Nat.mul w r))

/-- The packet starts at lift p of the low residue of z. -/
def packet (D r k h z w p n payload : Nat) : Bool :=
  scan w r (Nat.shiftLeft 1 D) (3 ^ (k + h)) (3 ^ k) n (z % (3 ^ k) + 3 ^ k * p) payload

/-- Binary joining keeps the stack shallow on large consecutive tables. -/
inductive Covered (D r k h z : Nat) : Nat → Nat → Prop
  | chunk {p n : Nat} (w payload : Nat) (ok : packet D r k h z w p n payload = true) :
      Covered D r k h z p n
  | join {p n m : Nat} (a : Covered D r k h z p n) (b : Covered D r k h z (p+n) m) :
      Covered D r k h z p (n+m)

#print axioms packet
#print axioms Covered
end CollatzLocal.Fold.Header.Cusp
end
