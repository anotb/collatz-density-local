module

/-! Prefixes are removed when five times the number of odd inputs
does not exceed three times the duration. The unknown higher bits
are processed together until a digit is required. -/
@[expose] public section
namespace CollatzLocal.WinterFloor

def tail : Nat → Nat → Nat → Bool
  | 0, d, _ => d == 0
  | n+1, d, z =>
    if d = 0 then true
    else if z % 2 = 0 then tail n (d-3) (z/2)
    else tail n (d+2) ((3*z+1)/2)

def scan (r : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, d, _, z => tail r d z
  | n+1, d, a, z =>
    if d = 0 then true
    else if z % 2 = 0 then
      scan r n (d-3) a (z/2) && scan r n (d+2) (3*a) ((3*(z+a)+1)/2)
    else
      scan r n (d-3) a ((z+a)/2) && scan r n (d+2) (3*a) ((3*z+1)/2)

#print axioms scan
end CollatzLocal.WinterFloor
end
