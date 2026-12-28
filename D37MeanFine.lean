module
public import D37MeanGrid

/-! Local inequalities for the fine stationary profile and the two coarse transitions. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

def N := 778240
def M := 14336
def G := 131072
def volume := 151115727451828506108272

def point (r : Nat) := r%2^31
def weight (r : Nat) := (r >>> 31)%2^59
def mass (r : Nat) := (r >>> 90)%2^77
def part (r : Nat) := (r >>> 167)%16384
def i0 (r : Nat) := (r >>> 181)%2^20
def j0 (r : Nat) := (r >>> 201)%2
def i1 (r : Nat) := (r >>> 202)%2^20
def j1 (r : Nat) := (r >>> 222)%4
def y (c : Nat) :=
  if c < 1024 then 128*c else 128*(1024+c%1024)*2^(c/1024-1)

def hit (x : Nat → Nat) (m a b d z l r : Nat) : Prop :=
  a=m ∨ (a+b < m ∧ d*x a+z ≤ l ∧ r ≤ d*x (a+b+1)+z)
instance (x : Nat → Nat) (m a b d z l r : Nat) : Decidable (hit x m a b d z l r) := by
  unfold hit; infer_instance

def Coarse (i : Nat) : Prop :=
  let q := grid i
  y i < y (i+1) ∧ p0 q+p1 q ≤ W ∧ w1 q ≤ 2 ∧
  hit y M (c0 q) (w0 q) 1 0 (2*y i) (2*y (i+1)) ∧
  hit y M (c1 q) (w1 q) 3 G (2*y i) (2*y (i+1))

instance (i : Nat) : Decidable (Coarse i) := by unfold Coarse; infer_instance

def min4 (f : Nat → Nat) (i w : Nat) : Nat :=
  if w=0 then f i else if w=1 then min (f i) (f (i+1))
  else if w=2 then min (min (f i) (f (i+1))) (f (i+2))
  else min (min (f i) (f (i+1))) (min (f (i+2)) (f (i+3)))

def Fine (f : Nat → Nat) (i : Nat) : Prop :=
  let r := f i
  let s := f (i+1)
  let v := 3*weight r
  let q := grid (part r)
  let a := 3*min4 (fun k => weight (f k)) (i0 r) (j0 r)
  let b := min4 (fun k => weight (f k)) (i1 r) (j1 r)
  point r < point s ∧ mass s = mass r + (point s - point r)*weight r ∧
  part r < M ∧ y (part r) ≤ point r ∧ point s ≤ y (part r+1) ∧
  hit (fun k => point (f k)) N (i0 r) (j0 r) 1 0 (2*point r) (2*point s) ∧
  hit (fun k => point (f k)) N (i1 r) (j1 r) 3 G (2*point r) (2*point s) ∧
  W*v ≤ 2^24*(a+b) ∧ p0 q*v ≤ 2^24*a ∧ p1 q*v ≤ 2^24*b

instance (f : Nat → Nat) (i : Nat) : Decidable (Fine f i) := by unfold Fine; infer_instance

structure Stationary (f : Nat → Nat) : Prop where
  start : point (f 0) = 0
  stop : point (f N) = 2^30
  left : mass (f 0) = 0
  total : mass (f N) = volume
  last : weight (f N) = 0
  checked : ∀ i < N, Fine f i

theorem combine {a b : Nat} {P : Nat → Prop} {o : Nat}
    (h : ∀ i < a, P (o+i)) (k : ∀ i < b, P (o+a+i)) :
    ∀ i < a+b, P (o+i) := by
  intro i hi
  by_cases ha : i<a
  · exact h _ ha
  simpa only [Nat.add_assoc,Nat.add_sub_of_le (by omega : a ≤ i)] using k (i-a) (by omega)

#print axioms combine
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
