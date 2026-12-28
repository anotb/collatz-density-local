module
public import D37PriorCore
public import D37NormalData

/-! An integer verifier for sparse mixed profile schedules. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Prior.Bank

/-- Packed predecessor records. -/
def D (z : Nat) := z % 1048576
def B (z : Nat) := (z >>> 20) % 2048
def K (z : Nat) := (z >>> 31) % 32
def pid (z : Nat) := (z >>> 36) % 2048
def mesh (z : Nat) := (z >>> 47) % 8192
def idx (z i : Nat) := (z >>> (60+14*i)) % 16384
def mirror (z : Nat) := (z >>> 74) % 8192
def refl (z : Nat) := (z >>> 87) % 8192

/-- Packed profile data. A sole release indicates the reflected rule.
For other profiles the first two releases pay corrections and upper roles. -/
def terms (p : Nat) := p % 8
def rank (p : Nat) := 1 + (p >>> 3) % 2
def old (p : Nat) := (p >>> 4) % 1024
def shift (p : Nat) := (p >>> 14) % 8192
def lag (p i : Nat) := (p >>> (27+10*i)) % 128
def mult (p i : Nat) := (p >>> (34+10*i)) % 8
def mass (p : Nat) := (p >>> 77) % 64

def wsum (p : Nat) (v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => wsum p v i + mult p i * v i

def price (p x : Nat) (v : Nat → Nat) (d : Nat) :=
  decide (Normal.lower x ≤ d) &&
  decide (mass p * d + Normal.upper (x-shift p) + 2 ≤ wsum p v (terms p) + Normal.lower x)

def reflected (p x i h d₀ d : Nat) :=
  decide (x ≤ 6144) && decide (i ≤ 6144) &&
  decide (Normal.upper i < d₀) &&
  decide (Normal.upper (6144-i) ≤ 20*65536) &&
  decide (Normal.upper h + 1 < Normal.upper (6144-i)) &&
  decide (Normal.upper (6144-i) * mass p + Normal.upper (h-shift p) + 2 ≤
            Normal.lower x * mass p + Normal.lower h) &&
  decide (d ≤ Normal.lower (6144-x))

def allowed (p z y i : Nat) : Bool :=
  decide (K y + rank p ≤ K z) && decide (lag p i ≤ B z) &&
  decide (B y + lag p i ≤ B z + 3 * (K z - (K y + rank p)))

def edges (f : Nat → Nat) (p z j : Nat) : Nat → Bool
  | 0 => true
  | i+1 => decide (idx z i < j) && allowed p z (f (idx z i)) i && edges f p z j i

def check (prof f : Nat → Nat) (q j : Nat) : Bool :=
  let z := f j
  let p := prof (pid z)
  let v := fun i => D (f (idx z i))
  decide (old p = q+50+13*(K z-rank p)) &&
    edges f p z j (terms p) &&
    if terms p = 1 then reflected p (mesh z) (mirror z) (refl z) (v 0) (D z)
    else price p (mesh z) v (D z)

def conforms (prof f : Nat → Nat) (q n : Nat) := scan (check prof f q) 1 n

theorem check_at {prof f : Nat → Nat} {q n i : Nat}
    (h : conforms prof f q n = true) (hi : 0 < i) (hn : i ≤ n) :
    check prof f q i = true := scan_at h hi (by omega)

#print axioms check_at
end CollatzLocal.Narrow.DensityRoute.Port.Prior.Bank
end
