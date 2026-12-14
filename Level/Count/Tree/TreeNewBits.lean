module

public import Level.Count.Tree.TreeBits

/-!
# Checking a lifted inverse-tree certificate

Each packet stores 64-bit lanes. The low table supplies the two side
arms, and a short recurrence follows the principal arm one trit further.
-/

@[expose] public section
namespace CollatzLocal.Narrow.NewPack

open CollatzLocal.Batch CollatzLocal.Narrow.Pack

def main : Nat := 76917044
def extra : Nat := 207107160
def short : Nat := 386904479

def minLanes (n x y : Nat) : Nat :=
  let hits := ((y + mask n - x) &&& mask n) >>> 63
  let m := (base - 1) * hits
  (x &&& m) + (y - (y &&& m))

def down (n x : Nat) : Nat :=
  (x - (x &&& (268435455 * repeatOnes n))) >>> 28

def turn (n x y : Nat) : Nat :=
  let t := main * x
  down n (minLanes n (134217727 * 268435456 * repeatOnes n)
    (minLanes n (t + y) (220 * t)))

def run (n r k : Nat) (p : Nat → Nat) : Nat → Bool → Nat → Nat
  | 0, side, h => pick n r k p h 3 (if side then 2 else 0)
  | t+1, side, h =>
    if side then
      let hop := fun j => pick n r k (run n r k p t false) j 4 2
      let v := pick n r k hop h 4 3
      turn n (down n (main * v)) (short * pick n r k p h 2 1)
    else
      let v := pick n r k (run n r k p t true) h 4 0
      turn n v (extra * pick n r k p h 4 0)

def check (n r k t : Nat) (p : Nat → Nat) (h : Nat) : Bool :=
  compareAll n (pick n r k p h 3 0) (run n r k p t false h) &&
  compareAll n (pick n r k p h 3 2) (run n r k p t true h) &&
  compareAll n (268435456 * pick n r k p h 3 1) (main * pick n r k p h 12 6)

def source (n r k : Nat) (get : Nat → Nat) (j : Nat) :=
  if j % 3 = 1 then
    let i := 4 * j + 2
    clean n ((main * select n k (get (i % r)) 4 (i / r)) >>> 28)
  else get j

end CollatzLocal.Narrow.NewPack
end
