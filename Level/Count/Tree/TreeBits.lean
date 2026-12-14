module

public import Level.Count.Base.GateBatchBasic

/-!
# Parallel arithmetic for rows of the 17-trit table

A packet contains a fixed low residue and all its upper digits. A linear
map on packet indices is a cyclic selection with a stride and an offset.
Every 64-bit field has a spare carry bit for checking inequalities.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Pack

open CollatzLocal.Batch

def join (n x y : Nat) := x + (y <<< (64 * n))

def bands (a b : Nat) : Nat → Nat
  | 0 => bound b - 1
  | l+1 =>
    let m := bands a b l
    join (a * b * 2 ^ l) m m

def gather (a x : Nat) : Nat → Nat → Nat
  | 0, l => x &&& bands a 1 l
  | k+1, l =>
    let t := gather a x k (l+1)
    (t ||| (t >>> (64 * ((a-1) * 2 ^ k)))) &&& bands a (2 ^ (k+1)) l

def copiesOf (n x : Nat) : Nat → Nat
  | 0 => x
  | k+1 =>
    let w := copiesOf n x k
    join (n * 2 ^ k) w w

def clean (n x : Nat) := x &&& (134217727 * repeatOnes n)

def select (n k x a o : Nat) :=
  clean n (gather a ((copiesOf n (clean n x) 4) >>> (64 * o)) k 0)

def pick (n r k : Nat) (p : Nat → Nat) (h a b : Nat) :=
  let j := a * h + b
  select n k (p (j % r)) a (j / r)

def compareAll (n x y : Nat) : Bool :=
  (y + mask n - x) &&& mask n == mask n

def checkRow (n r k : Nat) (p : Nat → Nat) (h : Nat) : Bool :=
  let f := pick n r k p h
  let a := 268435456 * f 3 0
  let b := 268435456 * f 3 1
  let c := 268435456 * f 3 2
  let x := 77570243 * f 12 2
  let y := 77570243 * f 12 6
  let z := 77570243 * f 12 10
  compareAll n a (x + 207470923 * f 4 0) &&
  compareAll n a (220 * x) &&
  compareAll n b y &&
  compareAll n c (z + 385948716 * f 2 1) &&
  compareAll n c (220 * z)

/-- A finite conjunction, split into short groups when checking the data. -/
def block (f : Nat → Bool) (s : Nat) : Nat → Bool
  | 0 => true
  | i+1 => f (s + i) && block f s i

/-- The decoder is only used to supply candidates. The hypotheses checked
by checkRow concern the decoded values, regardless of their encoding. -/
def unpack (w z : Nat) (part : Nat) :=
  ((z >>> (16 * part)) &&& (65535 * repeatOnes w)) <<< (64 * w * part)

def boost (r e x b : Nat) :=
  let bits := (e >>> (13 + b)) &&& r
  x + (((base - 1) * bits) &&& x) * ((1 <<< (1 <<< b)) - 1)

def decode (n z : Nat) :=
  let w := (n + 3) / 4
  let e := unpack w z 0 + unpack w z 1 + unpack w z 2 + unpack w z 3
  let r := repeatOnes n
  let x := (e &&& (8191 * r)) + 8192 * r
  let y := boost r e x 0
  let t := boost r e y 1
  (boost r e t 2) <<< 6

def page (n r k : Nat) (get : Nat → Nat) (j : Nat) :=
  if j % 3 = 1 then
    let i := 4 * j + 2
    clean n ((77570243 * select n k (get (i % r)) 4 (i / r)) >>> 28)
  else get j

/-- A checked interval, either directly or by concatenation. -/
inductive Cover (f : Nat → Bool) : Nat → Nat → Prop
  | kernel {s m : Nat} (h : block f s m = true) : Cover f s m
  | append {s m n : Nat} (l : Cover f s m) (r : Cover f (s+m) n) : Cover f s (m+n)

end CollatzLocal.Narrow.Pack
end
