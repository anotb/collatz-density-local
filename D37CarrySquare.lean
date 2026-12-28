module
public import D37CarryCore

/-! The diagonal product uses 32-bit coefficients. In a verified packet
the total number of ordered pairs is below the radix. -/
@[expose] public section
namespace CollatzLocal.CarryCheck
open Batch

def poly : Nat → Nat → Nat → Nat
  | 0, n, _ => if n = 0 then 0 else 1
  | k+1, n, A =>
    if n ≤ 1 then if n = 0 then 0 else 1 else
    let h := n/2
    let R := A >>> (64*h)
    let first := A % base
    let next := R % base
    poly k h (A % bound h) + (poly k (n-h) R <<< (32*(next-first)))

def fold (S h : Nat) := S ||| (S >>> h)
def broad (S : Nat) := fold (fold (fold (fold (fold S 16) 8) 4) 2) 1

def covered (o l b n A : Nat) :=
  let T := progression (32*o) l (b+5)
  let P := poly 13 n A
  Nat.beq ((broad (P*P) <<< (64*(A%base))) &&& T) T

inductive Row (w c o l b : Nat) : Prop where
  | read {n A} (hn : n < 65536) (a : checkWords w c n A) (p : covered o l b n A = true) :
      Row w c o l b

#print axioms Row.read
end CollatzLocal.CarryCheck
end
