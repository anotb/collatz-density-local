module
public import Level.Five.GateNarrowReceiverCheckDefs

/-! Only the eight zero runs of the present word enter its numerator. -/
@[expose] public section
namespace CollatzLocal.Fold.Header.Receiver.South

def value (u : Nat) : Nat :=
  let a0 := Nat.shiftLeft 1 (Nat.land (Nat.shiftRight u 63) 511)
  let a1 := Nat.shiftLeft (Nat.add 3 (Nat.mul 2 a0)) (Nat.land (Nat.shiftRight u 54) 511)
  let a2 := Nat.shiftLeft (Nat.add 9 (Nat.mul 2 a1)) (Nat.land (Nat.shiftRight u 45) 511)
  let a3 := Nat.shiftLeft (Nat.add 27 (Nat.mul 2 a2)) (Nat.land (Nat.shiftRight u 36) 511)
  let a4 := Nat.shiftLeft (Nat.add 81 (Nat.mul 2 a3)) (Nat.land (Nat.shiftRight u 27) 511)
  let a5 := Nat.shiftLeft (Nat.add 243 (Nat.mul 2 a4)) (Nat.land (Nat.shiftRight u 18) 511)
  let a6 := Nat.shiftLeft (Nat.add 729 (Nat.mul 2 a5)) (Nat.land (Nat.shiftRight u 9) 511)
  let a7 := Nat.shiftLeft (Nat.add 2187 (Nat.mul 2 a6)) (Nat.land u 511)
  a7

def check (b : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n+1, x, z =>
    let v := value (Nat.land z 4722366482869645213695)
    Nat.blt v b && Nat.beq (Nat.mod v 205891132094649) x &&
      check b n (Nat.add x 43046721) (Nat.shiftRight z 72)

inductive Range (D : Nat) : Nat → Nat → Prop
  | chunk {p n : Nat} (z : Nat) (ok : check (Nat.shiftLeft 1 D) n (1 + 43046721*p) z = true) :
      Range D p n
  | join {p n m : Nat} (a : Range D p n) (b : Range D (p+n) m) :
      Range D p (n+m)

#print axioms value
end CollatzLocal.Fold.Header.Receiver.South
end
