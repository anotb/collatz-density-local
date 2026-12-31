module

public import PowerRows

/-! The computation only needs arithmetic on packed natural numbers. -/

@[expose] public section
namespace CollatzLocal.Narrow.Rise

open Pack

def test (n r k : Nat) (p : Nat → Nat → Nat) (c h : Nat) : Bool :=
  let f := pick n r k (p c) h
  let g := pick n r k (p (min 13 (c+2))) h
  compareAll n (268435456 * f 3 0) (81806621 * g 12 1) &&
  compareAll n (268435456 * f 3 1) (81806621 * g 12 5 +
    (if c = 0 then 0 else 209772972) * f 4 1) &&
  compareAll n (268435456 * f 3 2) (81806621 * g 12 9 +
    (if c = 0 then 0 else 379992691) * pick n r k (p (c-1)) h 2 1)

#print axioms test

end CollatzLocal.Narrow.Rise
end
