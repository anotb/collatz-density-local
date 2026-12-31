module
public import ExactStep

/-! Variable stopping dates in a bounded tree. An arbitrary natural number
selects the branches to expand. The only dependence on the field table
is at the selected leaves. -/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Prune
open Close

variable {m n : Nat}

def branch (q y z : Nat) : Nat :=
  let width := q % 16777216
  if z = 4*y+1 then (q >>> 24) % (2^width)
  else q >>> (24+width)

def read (p : Prices m n) (v : Nat → Nat → Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, c, y => v c y
  | d+1, q, c, y =>
    if q = 0 then v c y
    else raisePrice p (fun i z => read p v d (branch q y z) i z) c y

def joinCost (p : Prices m n) (c y L R : Nat) :=
  p.a * L +
    if c = 0 then 0
    else if y%3 = 1 then quote p.b y * R
    else if y%3 = 2 then quote p.d y * R
    else 0

inductive Pocket (p : Prices m n) (v : Nat → Nat → Nat) : Nat → Nat → Nat → Nat → Prop
  | pay {d c y K q : Nat} (hc : c ≤ 13) (h : K ≤ read p v d q c y) : Pocket p v d c y K
  | merge {d c y L R K : Nat}
      (h : K ≤ 134217727 ∧ 268435456*K ≤ joinCost p c y L R)
      (top : Pocket p v d (min 13 (c+2)) (4*y+1) L)
      (one : c ≠ 0 → y%3 = 1 → Pocket p v d c ((4*y-1)/3) R)
      (two : c ≠ 0 → y%3 = 2 → Pocket p v d (c-1) ((2*y-1)/3) R) :
      Pocket p v (d+1) c y K

#print axioms read
#print axioms Pocket
end CollatzLocal.Narrow.RangePlus.Prune
end
