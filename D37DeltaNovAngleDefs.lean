module
/-! The angular test used by the integer replay. It uses two tangent
lines to majorize the logarithm after normalization by a power of two. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.NovAngle

def allowed (k : Nat) := k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=15 ∨ k=21 ∨ k=27

instance (k : Nat) : Decidable (allowed k) := by unfold allowed; infer_instance

def start (k : Nat) := if k=7 then 37 else if k=8 then 43 else if k=9 then 49 else
  if k=10 then 55 else if k=15 then 84 else if k=21 then 120 else 155

def pad (k : Nat) := if k=7 then 14 else if k=8 then 16 else if k=9 then 17 else
  if k=10 then 19 else if k=15 then 27 else if k=21 then 36 else 46

def power (a b : Nat) := Nat.log2 (a/b)
def base (a b : Nat) := b * 2^power a b
def den (a b : Nat) := 3000000 * base a b
def num (a b : Nat) :=
  let u := base a b
  693148 * power a b * (3*u) + min (3000000*(a-u)) (2000000*a-1783602*u)

def entry (k : Nat) := 500*k + 59*(k-2)

def Angle (m k c : Nat) : Prop :=
  0 < m ∧ m ≤ 960 ∧ allowed k ∧
    if m < start k then
      c^2*((m+2)*den (m+1) 1 + num (m+1) 1) ≤ (1024*k)^2 * den (m+1) 1
    else
      let a := m+pad k-6
      let b := start k+pad k-6
      (500*c)^2*((m+pad k)*den a b + 3*num a b) ≤ (1024*entry k)^2 * den a b

instance (m k c : Nat) : Decidable (Angle m k c) := by unfold Angle; infer_instance

def check (m k c : Nat) : Bool := decide (Angle m k c)

theorem checked {m k c : Nat} (h : check m k c = true) : Angle m k c :=
  of_decide_eq_true h

#print axioms checked
end CollatzLocal.Narrow.DensityRoute.Port.NovAngle
end
