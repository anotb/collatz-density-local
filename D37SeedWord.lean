module
public import Init

/-! Simultaneous rejection tests for ranks 30 through 38. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Peel

set_option exponentiation.threshold 110000
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def B : Nat := 2^196
def H : Nat := 2^195
def L : Nat := 2^132
def rep (n : Nat) := (B^n-1)/(B-1)
def progression (n : Nat) := ((n-1)*B^n+1-rep n)/(B-1)
def start (n a d : Nat) := a*rep n + d*progression n

def turn (n k x : Nat) :=
  ((H*rep n+x)-3^k*(x &&& (H*rep n-x))) &&& ((L-1)*rep n)

def peel (n : Nat) : Nat → Nat → Nat
  | 0,x => x
  | k+1,x => peel n k (turn n k x)

def flags (n j a d : Nat) :=
  let m := L*rep n
  m &&& (m-peel n j (start n a d))

def sums (x s : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => sums x s k + (x >>> (196*(s*k)))

def test (n j a d s p : Nat) :=
  let r := rep n
  let f := flags n j a d
  H*r &&& ((H+p*L)*r - sums f s 41) == H*r

structure Case where
  n : Nat
  a : Nat
  s : Nat
  p : Nat

def cfg (j : Nat) : Case :=
  match j with
  | 30 => ⟨97787,1967922047759567949993808734887831005210,2187,1⟩
  | 31 => ⟨38057,1967922047759567949990435414579592275994,729,1⟩
  | 32 => ⟨18147,1967922047759567949980316071328272372293,243,2⟩
  | 33 => ⟨11510,1967922047759567949949958041574312661190,81,4⟩
  | 34 => ⟨9298,1967922047759567949858883952312433527881,27,8⟩
  | 35 => ⟨8561,1967922047759567949585661684526796127954,9,17⟩
  | 36 => ⟨8315,1967922047759567948765994881169883928173,3,22⟩
  | 37 => ⟨8233,1967922047759567946307144565734444327951,1,30⟩
  | 38 => ⟨24617,1967922047759567938929693051616343532559,1,38⟩
  | _ => ⟨0,0,0,0⟩

def works (j : Nat) :=
  let data := cfg j
  test data.n j data.a (3^(min j 37)) data.s data.p

theorem rank37 : works 37 = true := by decide +kernel
#print axioms rank37
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Peel
end
