module
public import Level.Five.GateNarrowCompactProof

/-! A price class mask is repeated on its 729 lifts. -/
@[expose] public section
namespace CollatzLocal.CarryCheck
open CollatzLocal.Narrow.Compact

def copiesOf (T : ℕ) : ℕ → ℕ
  | 0 => T
  | k+1 =>
    let U := copiesOf T k
    let L := 6561 * 3^k
    U ||| (U <<< L) ||| (U <<< (2*L))

def screen (p T : ℕ) : Bool :=
  let U := copiesOf T 6
  Nat.beq (U &&& search 38 8 1 (4782969*(p-1)) 4) U

def seek (p : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (u,T)::r => if p = u then T else seek p r

inductive Screened : List (ℕ × ℕ) → Prop
  | nil : Screened []
  | cons {u T r} (h : screen u T = true) (g : Screened r) : Screened ((u,T)::r)

def testFee (F : ℕ → ℕ) (classes : List (ℕ × ℕ)) (a : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 =>
    let t := a+n
    (Nat.beq (F t) 0 || (seek (F t) classes).testBit t) && testFee F classes a n

inductive FeeTest (F : ℕ → ℕ) (classes : List (ℕ × ℕ)) : ℕ → ℕ → Prop where
  | piece {a n} (h : testFee F classes a n = true) : FeeTest F classes a (a+n)
  | add {a b c} (l : FeeTest F classes a b) (r : FeeTest F classes b c) : FeeTest F classes a c

#print axioms FeeTest.add
end CollatzLocal.CarryCheck
end
