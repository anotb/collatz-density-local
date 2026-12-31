module

public import PlusFloor

/-!
# Four copies suffice for the small strides

The lift test only uses multipliers 2, 3 and 4 with a smaller intercept.
A lane reads at most index 4n−1. This permits two doublings instead of
four before the bit selection.
-/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Wide
open Pack

def select4 (n k x a o : Nat) : Nat :=
  clean n (gather a ((copiesOf n (clean n x) 2) >>> (64*o)) k 0)

def pick4 (n r k : Nat) (p : Nat → Nat) (h a b : Nat) : Nat :=
  let j := a*h+b
  select4 n k (p (j%r)) a (j/r)

def fast (n r k a b d : Nat) (w v l m : Nat → Nat) (h : Nat) : Bool :=
  let f := fun z => clean n (w (3*h+z))
  let g := fun z => pick4 n (3*r) k v (3*h+z) 4 1
  let i := pick4 n r k l h
  compareAll n (i 3 0) (f 0) &&
  compareAll n (i 3 1) (f 1) &&
  compareAll n (i 3 2) (f 2) &&
  compareAll n (268435456 * f 0) (a * g 0) &&
  compareAll n (268435456 * f 1) (a * g 1 + b * i 4 1) &&
  compareAll n (268435456 * f 2) (a * g 2 + d * pick4 n r k m h 2 1)

#print axioms fast
end CollatzLocal.Narrow.RangePlus.Wide
end
