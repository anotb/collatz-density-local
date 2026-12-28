module
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Bellman

structure Frame where
  n : Nat
  v : Nat
  h : Nat
  deriving DecidableEq

def den (f : Frame) := f.h + if f.v = 5 then 13 else 23
def used (s i : Nat) := (s >>> (4*i)) % 16
def bump (s i : Nat) := s + 16^i
def bonus (d : Nat) := min 1850 (1414 + 66*d/100)

def trim (s v : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => trim s v n + min v (used s n)*16^n

def carry (f g : Frame) (s : Nat) :=
  trim s g.v f.n * 16^(g.n-f.n)

def next (f : Frame) (tail : List Frame) (s : Nat) :=
  match tail with
  | [] => 0
  | g::_ => carry f g s

inductive Epoch (f : Frame) (out : Nat → Prop) : Nat → Nat → Prop where
  | stop {s} (hs : out s) : Epoch f out s 0
  | mono {s i a r} (hs : out s)
      (hi : i < f.n) (hc : used s i < f.v)
      (ha : Epoch f out (bump s i) a) (hr : r ≤ a+1000) : Epoch f out s r
  | pair {s i j a b r} (hs : out s)
      (hi : i < f.n) (hc : used s i < f.v)
      (hj : j < f.n) (hd : used s j < f.v)
      (hop : used s i % 2 ≠ used s j % 2)
      (ha : Epoch f out (bump s i) a) (hb : Epoch f out (bump s j) b)
      (hle : b ≤ a) (hr : r ≤ b+bonus (a-b)) : Epoch f out s r

def Game : List Frame → Nat → Nat → Prop
  | [], _, _ => True
  | f::tail, s, p =>
    ∀ u : Nat, u ≤ p^2 →
      ∃ y r : Nat, min (u+1) (p^2) ≤ y^2 ∧
        p^2*den f ≤ u*den f + 4*r^2 ∧
        Epoch f (fun z => Game tail (next f tail z) y) s r

#print axioms Game
#print axioms Epoch
end CollatzLocal.Narrow.DensityRoute.Port.Bellman
end
