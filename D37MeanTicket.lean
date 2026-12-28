module
public import D37MeanTapes
public import D37MeanTable

/-! Scaled endpoint locations and weights, independent of any stopped path payment. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
open Intake
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 6000

def Z : Nat := K * 2^76
def numerator (t i : Nat) := (tape t).a+2*K*(((tape t).q >>> (196*i)) % 2^196)

def positive (t k : Nat) := G*((426725071892609237027*2^7+k)*2^t)
def negative (t i : Nat) := G*numerator t i*2^76
def clip (t i k : Nat) := min (2^30*Z) (positive t k-negative t i)

def foot (a : Nat) := a % 2^20
def cell (a : Nat) := (a >>> 20)%2^14
def localMass (a : Nat) := a >>> 34

def key (v : Nat → Nat) (c : Nat) := v c % 2^20
def ordinate (v : Nat → Nat) (c : Nat) := v c >>> 20

def Vertex (v : Nat → Nat) (c : Nat) : Prop :=
  key v c ≤ N ∧ point (profile (key v c)) = y c ∧ mass (profile (key v c)) = ordinate v c
instance (v : Nat → Nat) (c : Nat) : Decidable (Vertex v c) := by unfold Vertex;infer_instance

def Location (v : Nat → Nat) (t i k a : Nat) : Prop :=
  let j := foot a
  let r := profile j
  let q := clip t i k
  j < N ∧ point r*Z ≤ q ∧ q ≤ point (profile (j+1))*Z ∧ cell a = part r ∧
    localMass a = (mass r-ordinate v (cell a))*Z+(q-point r*Z)*weight r

instance (v : Nat → Nat) (t i k a : Nat) : Decidable (Location v t i k a) := by
  unfold Location;infer_instance

def leftKey (a : Nat) := a % 2^256
def rightKey (a : Nat) := a >>> 256

def Ticket (v : Nat → Nat) (data : Nat → Nat → Nat) (t i : Nat) : Prop :=
  let a := data t i
  Location v t i 1 (leftKey a) ∧ Location v t i 511 (rightKey a) ∧
  cell (leftKey a) ≤ cell (rightKey a)
instance (v : Nat → Nat) (data : Nat → Nat → Nat) (t i : Nat) : Decidable (Ticket v data t i) := by
  unfold Ticket;infer_instance

theorem scale_pos : 0 < Z := by decide +kernel
#print axioms scale_pos
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
