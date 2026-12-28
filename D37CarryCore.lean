module
public import Level.Five.GateBatchProof

/-! Simultaneous inverse reconstruction, followed by a test of pair sums. -/
@[expose] public section
namespace CollatzLocal.CarryCheck
open Batch

/-- Before a step, each lane contains a numerator multiplied by 3 to the
power of the number of already removed marks. -/
def backward (R M : Nat) : Nat → Nat → Nat → Bool
  | 0, X, Z => Nat.beq X 0 && Nat.beq Z (11*R)
  | d+1, X, Z =>
    let P := low R X
    let Y := move X P
    let T := 88574 * P
    Nat.beq (X &&& M) 0 && Nat.beq (Y &&& M) 0 &&
    Nat.beq ((Y+M-T) &&& M) M &&
    backward R M d (Y-T) (Z+P)

def checkWords (w c n A : Nat) : Prop :=
  0 < n ∧ w ≤ 40 ∧ c < 531441 ∧ ordered n 0 524288 A ∧
  backward (repeatOnes n) (mask n) w (c*repeatOnes n + 531441*A) 0 = true

instance (w c n A : Nat) : Decidable (checkWords w c n A) := by
  unfold checkWords
  infer_instance

/-- Shift the bitset S by each of the offsets in A. -/
def union (S : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, A => (S <<< (A % base)) ||| union S n (A >>> 64)

def progression (o l b : Nat) :=
  let B := 1 <<< b
  (((1 <<< (l*B))-1) / ((1 <<< B)-1)) <<< o

def checkPairs (o l b n A : Nat) :=
  let T := progression o l b
  Nat.beq (union (union 1 n A) n A &&& T) T

inductive Accepted (w c o l b : Nat) : Prop where
  | read {n A} (a : checkWords w c n A) (p : checkPairs o l b n A = true) : Accepted w c o l b

#print axioms Accepted.read
end CollatzLocal.CarryCheck
end
