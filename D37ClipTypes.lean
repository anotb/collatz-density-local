module

public import Level.Five.GateFoldBase
public import Level.Five.GateNarrowProfileWindow

@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip

open Finset Real

open CollatzPosDens.Level.FixedTime _root_.CollatzLocal.Fold

def Row (m k q x y : ℕ) : Prop :=
  ∃ w : BWord, w.length = m ∧ ones w ≤ k ∧
    y ≡ x + q * 3^(k-ones w) * numerator w [MOD 2^m]

def Pair (m k q x y : ℕ) : Prop :=
  ∃ u v : BWord, u.length = m ∧ v.length = m ∧ ones u ≤ k ∧ ones v ≤ k ∧
    y ≡ x + q * 3^(k-ones u) * numerator u + q * 3^(k-ones v) * numerator v [MOD 2^m]

def Radius (m k : ℕ) (t : ℝ) : Prop :=
  ∀ q : ℕ, Odd q → Gauss.Expands (Gauss.shift t) (range (2^m)) (Row m k q)

def Radius2 (m k : ℕ) (t : ℝ) : Prop :=
  ∀ q : ℕ, Odd q → Gauss.Expands (Gauss.shift t) (range (2^m)) (Pair m k q)

def cap (b : ℕ) : ℝ := if b = 3 then 950/1000 else if b = 4 then 665/1000 else
     if b = 5 then 500/1000 else 182/1000
def variance (b : ℕ) : ℝ := if b = 3 then 4/7 else if b = 4 then 68075/100000 else
     if b = 5 then 786/1000 else 886/1000
def threshold (b : ℕ) : ℝ := if b = 3 then 8/3 else if b = 4 then 359/100 else b
def Step : Prop :=
  ∀ {m b k : ℕ} {a d t : ℝ}, 3 ≤ b → b ≤ 6 → b ≤ k →
    0 < a → threshold b * a < d → d * a ≤ cap b → 0 < t →
    t^2 ≤ d^2 * (1 - variance b * a^2) →
    (∀ j : ℕ, j ≤ b → Radius m (k-j) (d-j*a)) →
    Radius (m+b) k t
def One : Prop :=
  ∀ {m k : ℕ} {a d t : ℝ}, 1 ≤ k → 0 < a → 0 < d → 0 < t →
    t^2 ≤ d^2 * (1 - a^2/4) →
    Radius m k d → Radius m (k-1) (d-a) → Radius (m+1) k t

#print axioms Row
#print axioms Pair
#print axioms Step
#print axioms One

end CollatzLocal.Narrow.DensityRoute.Port.Clip
end
end
