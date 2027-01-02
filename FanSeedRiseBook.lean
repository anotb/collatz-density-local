module
public import FanSeedRiseDef
public import D37FrugalOrbitRaw
public import D37GatherFastRaw
public import D37FrugalSheetRaw

/-! The upper price follows the product of the selected rational factors.
The same binary decisions update all the lanes in a page. -/
@[expose] public section
namespace CollatzLocal.Frugal.Rise.Gain
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Profile
open Batch PredictJet
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000
set_option exponentiation.threshold 4000000

def upperBase := 289406976
def upperCost := 1 + upperBase^16 / R^15
def loss (k : Nat) := 2^32 - (1 + (2^k)^16 * 2^32 / (2^k+1)^16)

def bump (k x : Nat) := (x+(2^k-1))/2^k
def down (k c : Nat) := c - loss k*c/2^32

def scalar (den : Nat) : Nat → Nat → Nat → Nat
  | 0, _, c => c
  | i+1, x, c =>
    let k := 22-i
    let y := x + bump k x
    if y ≤ den then scalar den i y (down k c) else scalar den i x c

def cost (x d : Nat) := scalar (upperBase*d) 23 (x+d-1) upperCost

def upper (n den : Nat) : Nat → Nat → Nat → Nat
  | 0, _, c => c
  | i+1, x, c =>
    let k := 22-i
    let u := slice n (63-k) k (x+(2^k-1)*repeatOnes n)
    let b := (base-1)*flags n den (x+u)
    upper n den i (x + (b &&& u)) (c - (b &&& slice n 32 32 (loss k*c)))

def test (n x d : Nat) := upper n (upperBase*d) 23 (x+d-repeatOnes n) (upperCost*repeatOnes n)

def judge (n bound x d e f : Nat) : Bool :=
    leAll n (x+d-repeatOnes n) (upperBase*d) &&
    leAll n (x+e-repeatOnes n) (upperBase*e) &&
    leAll n (x+f-repeatOnes n) (upperBase*f) &&
    leAll n (test n x d + test n x e + test n x f + 135*repeatOnes n) (bound*repeatOnes n)

theorem initial : upperCost < 2^30 := by decide +kernel
#print axioms initial
end CollatzLocal.Frugal.Rise.Gain
end

/-! Pressure kernel at seventeen child trits. -/
@[expose] public section
namespace CollatzLocal.Frugal.Rise.Gain
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Profile
open Batch PredictJet
set_option maxHeartbeats 7000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 4000000

abbrev rule : Config := _root_.CollatzLocal.Narrow.DensityRoute.Port.Profile.SeedRise.rule
def stride := 19683

def rowCheck (W : Nat → Nat) (x y : Nat) :=
  let u := rule.L * band (get stride W x 3) 0
  let d := y - repeatOnes N
  x%3 == 0 || (leAll N (repeatOnes N) y && caps N 33 y &&
    judge K rule.peak u (band d 0) (band d 1) (band d 2))

def pass (W : Nat → Nat) : Nat → Nat → Nat × Bool
  | 0, x => (pre rule stride W 19 x,true)
  | t+1, x =>
    let prev := pass W t (jump stride x)
    let y := next rule stride W x prev.1
    (y,prev.2 && rowCheck W x y)

theorem count : 3 * stride = 3^10 := by decide
#print axioms count
end CollatzLocal.Frugal.Rise.Gain
end

/-! Read the data in orbit order. Concatenate consecutive nonzero digit
columns before checking the three price comparisons. -/
@[expose] public section
namespace CollatzLocal.Frugal.Rise.Gain.Stack
open Batch PredictJet
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 4000000

def fetch (W : Nat → Nat) (z t : Nat) :=
  Gather.Fast.pull t (z/stride) (W (z%stride))

def take (W : Nat → Nat) (z t : Nat) :=
  if z%3 = 0 then shrink (rule.a * Gather.Fast.pull t 0 (fetch W (4*z+1) 4))
  else fetch W z t

def value (W : Nat → Nat) (x : Nat) :=
  if x%3 = 1 then rule.g * take W (4*(x/3)+1) 4
  else if x%3 = 2 then rule.b * take W (2*(x/3)+1) 2
  else 0

def step (W : Nat → Nat) (x y : Nat) :=
  shrink (value W x + rule.a * Gather.Fast.pull 4 ((4*x+1)/(3*stride)) y)

def baseLine (W : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | t+1, x => step W x (baseLine W t (jump stride x))

structure BatchState where
  endPage : Nat
  ok : Bool
  length : Nat
  u : Nat
  d : Nat
  e : Nat
  f : Nat

def push (h j : Nat) := h + (j <<< 139968)

def add (W : Nat → Nat) (x : Nat) (r : BatchState) :=
  let y := step W x r.endPage
  if x%3 = 0 then {r with endPage := y} else
    let u := rule.L * Gather.Fast.pullK (x/stride) (W (x%stride))
    let d := y - repeatOnes N
    { endPage := y
      ok := r.ok && leAll N (repeatOnes N) y && caps N 33 y
      length := K+r.length
      u := push u r.u
      d := push (band d 0) r.d
      e := push (band d 1) r.e
      f := push (band d 2) r.f : BatchState }

def rows (W : Nat → Nat) (tail : Nat) : Nat → Nat → BatchState
  | 0, _ => ⟨tail,true,0,0,0,0,0⟩
  | t+1, x => add W x (rows W tail t (jump stride x))

def verify (r : BatchState) := r.ok && judge r.length rule.peak r.u r.d r.e r.f

def advance : Nat → Nat → Nat
  | 0, x => x
  | i+1, x => advance i (jump stride x)

def invoice (W : Nat → Nat) (t x : Nat) :=
  verify (rows W (baseLine W 19 (advance t x)) t x)

theorem first (x : Nat) : advance 1 x = jump stride x := rfl
#print axioms first
end CollatzLocal.Frugal.Rise.Gain.Stack
end

/-! Each file stores all 81 columns of one lower residue. Its total
and bounds are checked before the columns enter the pressure comparison. -/
@[expose] public section
namespace CollatzLocal.Frugal.Rise.Gain.Books
open Batch
set_option maxHeartbeats 7200000
set_option maxRecDepth 22000
set_option exponentiation.threshold 4000000

abbrev Bank := Nat → Nat → Nat
def grid (B : Bank) (q : Nat) := B (q%243) (q/243)
def within (W : Nat → Nat) : Nat → Bool
  | 0 => true
  | j+1 => within W j && size rule (W j)
def chips (W : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => chips W j + W j % (base-1)
def tested (W : Nat → Nat) (amount : Nat) : Prop :=
  within W 81 = true ∧ chips W 81 = amount

def good (B : Bank) (i : Nat) : Prop :=
  i%3 ≠ 0 → within (B i) 81 = true

def money (B : Bank) (i : Nat) :=
  if i%3 = 0 then 0 else chips (B i) 81

def total (B : Bank) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total B a n + money B (a+n)

def Receipt (B : Bank) (a n v : Nat) : Prop :=
  (∀ i, a ≤ i → i < a+n → good B i) ∧ total B a n = v

def Sheet (B : Bank) (x s j k : Nat) : Prop :=
  ∀ i, j ≤ i → i < j+k → Stack.invoice (grid B) s (x+729*i) = true

variable {B : Bank} {a n v m w x s j : Nat}

theorem zero (B : Bank) (i : Nat) (h : i%3 = 0) : Receipt B i 1 0 := by
  constructor
  · intro l h₁ h₂
    have : l = i := by omega
    subst l
    exact fun hn => False.elim (hn h)
  · simp [total,money,h]

theorem one {F : Nat → Nat} (B : Bank) (i : Nat) (hi : i%3 ≠ 0)
    (hp : B i = F) (h : tested F v) : Receipt B i 1 v := by
  constructor
  · intro l h₁ h₂
    have : l = i := by omega
    subst l
    intro _
    rw [hp]
    exact h.1
  · simp [total,money,hi,hp,h.2]

theorem total_join (B : Bank) (a n m : Nat) :
    total B a (n+m) = total B a n + total B (a+n) m := by
  induction m with
  | zero => simp [total]
  | succ k ih =>
    rw [← Nat.add_assoc, total, ih, total, Nat.add_assoc, Nat.add_assoc a]

theorem Receipt.join (l : Receipt B a n v) (r : Receipt B (a+n) m w) :
    Receipt B a (n+m) (v+w) := by
  constructor
  · intro i hi ht
    by_cases h : i<a+n
    · exact l.1 i hi h
    exact r.1 i (by omega) (by omega)
  · rw [total_join,l.2,r.2]

theorem single (B : Bank) (x s j : Nat)
    (h : Stack.invoice (grid B) s (x+729*j) = true) : Sheet B x s j 1 := by
  intro i hi ht
  have : i = j := by omega
  exact this.symm ▸ h

theorem Sheet.join (l : Sheet B x s j n) (r : Sheet B x s (j+n) m) :
    Sheet B x s j (n+m) := by
  intro i hi ht
  by_cases h : i<j+n
  · exact l i hi h
  exact r i (by omega) (by omega)

#print axioms zero
#print axioms one
#print axioms Receipt.join
#print axioms Sheet.join
end CollatzLocal.Frugal.Rise.Gain.Books
end

/-! A comparison at every lift of one short residue proves a whole
arc of the reduced cycle. Endpoints are checked by exact iteration. -/
@[expose] public section
namespace CollatzLocal.Frugal.Rise.Gain.Books
set_option maxHeartbeats 8400000
set_option maxRecDepth 14000

inductive Run (B : Bank) : Nat → Nat → Nat → Prop where
  | step {x s y : Nat} (sheets : Sheet B x s 0 81) (start : x < 729)
      (stop : Stack.advance s x % 729 = y) : Run B x s y
  | join {x s y t z : Nat} (first : Run B x s y) (last : Run B y t z) :
      Run B x (s+t) z

theorem turn : Stack.advance 729 0 % 729 = 0 := by decide +kernel

#print axioms turn
#print axioms Run.join
end CollatzLocal.Frugal.Rise.Gain.Books
end

