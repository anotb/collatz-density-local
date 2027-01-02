module
public import FanCode
public import TritCubePredict

/-!
# Short binary blocks in a ternary address

The first width in ds describes the last letters of the inverse word.
Those letters predict the low bits of the code. Adding two to the exponent
of three preserves the multiplier modulo four and also defines guesses
whose rank would exceed the remaining rank.
-/

@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset Predict

def qprod (Q : Bool → ℝ) (v : List Bool) : ℝ := (v.map Q).prod

def theta (A : Finset ℕ) (r : ℕ → ℕ) (i d p y : ℕ) : ℝ :=
  ((cohort A r (i+d) (p + 2^i*y)).card : ℝ) / (cohort A r i p).card

def offset (k : ℕ) (v : List Bool) : ℕ := 3^(k+2-rank v) * num v

def shift (d k y : ℕ) (u v : List Bool) : ℕ :=
  (y + offset k v % 2^d + 2^d - offset k u % 2^d) % 2^d

def D (A : Finset ℕ) (r : ℕ → ℕ) (Q : Bool → ℝ) (x i d k : ℕ) (u : List Bool) : ℝ :=
  2^d * ∑ v ∈ words d, qprod Q v *
    theta A r i d (r x % 2^i) (shift d k (r x / 2^i % 2^d) u v)

def denom (A : Finset ℕ) (r : ℕ → ℕ) (Q : Bool → ℝ) (x : ℕ) :
    ℕ → List ℕ → List Bool → ℝ
  | _, [], _ => 1
  | i, d::ds, w => D A r Q x i d (rank w) (w.drop ds.sum) *
      denom A r Q x (i+d) ds (w.take ds.sum)

def logD (A : Finset ℕ) (r : ℕ → ℕ) (Q : Bool → ℝ) (x : ℕ) :
    ℕ → List ℕ → List Bool → ℝ
  | _, [], _ => 0
  | i, d::ds, w => lg (D A r Q x i d (rank w) (w.drop ds.sum)) +
      logD A r Q x (i+d) ds (w.take ds.sum)

def decode (l t : ℕ) (A : Finset ℕ) (Q : Bool → ℝ) (ds : List ℕ) (a : Item) : ℝ :=
  (2:ℝ)^t / A.card * qprod Q a.2 / denom A (code l t) Q a.1 0 ds a.2

#print axioms decode
end CollatzLocal.TritCube.Path.Fan
end
end
