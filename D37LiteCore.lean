module
public import D37PriorPower
public import D37NormalData

/-! A rank-13-only mixed ledger. The current header duration is absent. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Lite

open Prior (scan scan_at upper)
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

def count := 3
def qOf (_ : Nat) := 340
def wOf (i : Nat) := if i = 0 then 3 else if i = 1 then 8 else 128
def ppm (i : Nat) := if i = 0 then 4445 else if i = 1 then 65525 else 159734
def D (z : Nat) := z % 2097152
def B (z : Nat) := (z >>> 21) % 4096
def K (z : Nat) := (z >>> 33) % 64
def pid (z : Nat) := (z >>> 39) % 512
def mesh (z : Nat) := (z >>> 48) % 8192
def idx (z i : Nat) := (z >>> (61+12*i)) % 4096
def mirror (z : Nat) := (z >>> 73) % 8192
def refl (z : Nat) := (z >>> 86) % 8192

def terms (p : Nat) := p % 8
def rank (_p : Nat) := 1
def old (p : Nat) := (p >>> 3) % 4096
def shift (p : Nat) := (p >>> 15) % 8192
def lag (p i : Nat) := (p >>> (28+13*i)) % 512
def mult (p i : Nat) := (p >>> (37+13*i)) % 16
def mass (p : Nat) := (p >>> 93) % 16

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

def ref (z j : Nat) := (z >>> (48 + 24*j)) % 4096
def exp (z j : Nat) := (z >>> (60 + 24*j)) % 4096
def pay (z : Nat) :=
  3*274877906944 + 5*upper (exp z 0) + 120*upper (exp z 1) + 8064*upper (exp z 2)
def bill (z : Nat) :=
  decide (D z = 256 * (D z / 256)) &&
  decide ((pay z)^256 * 2^(D z/256) ≤ 2^13056)

structure Witness where
  profile : Nat → Nat
  coarse : Nat → Nat → Nat
  fine : Nat → Nat
  top : Nat → Nat

def need (s : Witness) (z j : Nat) : Bool :=
  let y := s.coarse j (ref z j)
  decide (ref z j ≤ s.top j) && decide (K y ≤ K z) &&
  decide (B y ≤ B z + 3 * (K z-K y)) && decide (256*exp z j ≤ D y)

def fineCheck (s : Witness) (j : Nat) :=
  let z := s.fine j
  if pid z = 0 then bill z && scan (need s z) 0 3
  else check s.profile s.fine 1560 j

def coarseCheck (s : Witness) (t j : Nat) := check s.profile (s.coarse t) 340 j

def initial (s : Witness) (t : Nat) :=
  let z := s.coarse t 0
  decide (K z = 0) && decide (B z = 0) && decide (ppm t ≤ 1000000) &&
    decide ((1000000-ppm t)^65536 * 2^(D z) ≤ 1000000^65536)

def legal (p : Nat) : Bool :=
  decide (1 ≤ terms p) && decide (terms p ≤ 5) && decide (2 ≤ mass p) &&
    decide (mass p = wsum p (fun _ => 1) (terms p))

def pack (f : Nat → Bool) (a n : Nat) :=
  scan (fun j => scan f (a+128*j) (min 128 (n-128*j))) 0 ((n+127)/128)

theorem in_pack {f : Nat → Bool} {a n i : Nat} (h : pack f a n = true)
    (lo : a ≤ i) (hi : i < a+n) : f i = true := by
  have y : scan f (a+128*((i-a)/128)) (min 128 (n-128*((i-a)/128))) = true :=
    scan_at (f:=fun j => scan f (a+128*j) (min 128 (n-128*j)))
      (a:=0) (n:=(n+127)/128) h (Nat.zero_le ((i-a)/128)) (by omega)
  exact scan_at y (by omega) (by omega)

structure Ready (s : Witness) (n : Nat) : Prop where
  legalAll : pack (fun p => legal (s.profile p)) 0 512 = true
  first : scan (initial s) 0 3 = true
  small : ∀ t < 3, pack (coarseCheck s t) 1 (s.top t) = true
  large : pack (fineCheck s) 0 (n+1) = true

#print axioms in_pack

end CollatzLocal.Narrow.DensityRoute.Port.Lite
end
