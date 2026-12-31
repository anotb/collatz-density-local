module

public import Level.Five.GateNarrowTreeBits

/-!
# A seven-trit table for fast receivers

One credit is half of a halving. A rise adds four credits, capped at
26. A side costs one credit at exponent two and three at exponent one.
This keeps five halvings in reserve per pair of odd departures.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Renew.Fast

open Pack

def test (n r k : Nat) (p : Nat → Nat → Nat) (c h : Nat) : Bool :=
  let f := pick n r k (p c) h
  let g := pick n r k (p (min 26 (c+4))) h
  compareAll n (268435456 * f 3 0) (88550676 * g 12 1) &&
  compareAll n (268435456 * f 3 1) (88550676 * g 12 5 +
    (if c = 0 then 0 else 213249926) * pick n r k (p (c-1)) h 4 1) &&
  compareAll n (268435456 * f 3 2) (88550676 * g 12 9 +
    (if c < 3 then 0 else 371289686) * pick n r k (p (c-3)) h 2 1)

def row (w : Nat → Nat → Nat) (c i : Nat) : Prop :=
  268435456 * w c (3*i) ≤ 88550676 * w (min 26 (c+4)) (12*i+1) ∧
  268435456 * w c (3*i+1) ≤ 88550676 * w (min 26 (c+4)) (12*i+5) +
    (if c = 0 then 0 else 213249926 * w (c-1) (4*i+1)) ∧
  268435456 * w c (3*i+2) ≤ 88550676 * w (min 26 (c+4)) (12*i+9) +
    (if c < 3 then 0 else 371289686 * w (c-3) (2*i+1))

structure Table (w : Nat → Nat → Nat) : Prop where
  tip : 0 < w 1 5
  bound : ∀ c i, c ≤ 26 → w c i ≤ 64 * w 1 5
  rows : ∀ c i, c ≤ 26 → row w c i

def Certificate : Prop := ∃ w, Table w

theorem prices :
    (88550676 : Nat)^5 * 4^4 ≤ 268435456^5 ∧
    (213249926 : Nat)^5 * 4^4 ≤ 268435456^5 * 3^4 ∧
    (371289686 : Nat)^5 * 2^4 ≤ 268435456^5 * 3^4 := by
  decide +kernel

#print axioms test
#print axioms prices
end CollatzLocal.Narrow.Renew.Fast
end
