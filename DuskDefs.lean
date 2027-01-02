module

/-! The packet test evaluates a numerator and reads its last binary
position from the same zero-run fields. The histogram uses 112 bits per
group of four positions. -/

@[expose] public section
namespace CollatzLocal.Fold.Header.Dusk

/-- The low field counts the trailing zeros in the word. -/
def tail (w payload : Nat) : Nat :=
  Nat.land payload (Nat.sub (Nat.shiftLeft 1 w) 1)

def gaps (w : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | r+1, z =>
    Nat.shiftLeft (Nat.add (3 ^ r) (Nat.mul 2 (gaps w r (Nat.shiftRight z w))))
      (tail w z)

def stamp (e : Nat) : Nat := Nat.shiftLeft 1 (Nat.mul 112 (Nat.div e 4))

def scan (w r b q step H : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, A => Nat.beq A H
  | n+1, x, z, A =>
    let v := gaps w r z
    Nat.blt v b && Nat.beq (Nat.mod v q) x &&
      scan w r b q step H n (Nat.add x step) (Nat.shiftRight z (Nat.mul w r))
        (Nat.add A (stamp (tail w z)))

def packet (D r k h z w p n payload H : Nat) : Bool :=
  scan w r (Nat.shiftLeft 1 D) (3 ^ (k + h)) (3 ^ k) H n
    (z % (3 ^ k) + 3 ^ k * p) payload 0

/-- Consecutive tables are joined by adding their packed sums. -/
inductive Covered (D r k h z : Nat) : Nat → Nat → Nat → Prop
  | chunk {p n H : Nat} (w payload : Nat) (ok : packet D r k h z w p n payload H = true) :
      Covered D r k h z p n H
  | join {p n m H J : Nat} (a : Covered D r k h z p n H)
      (b : Covered D r k h z (p+n) m J) :
      Covered D r k h z p (n+m) (H+J)

#print axioms packet
#print axioms Covered
end CollatzLocal.Fold.Header.Dusk
end
