module
public import D37MeanNum

/-! Two payments per count, with 64 bits per payment. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
open Settle
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

def X := 2^64
def mid := 2^63
def cap := 2^38
def W := 16774124
def reps (k : Nat) := ((1 <<< (64*k))-1)/(X-1)
def less (h x y : Nat) :=
  let r := h+x-y
  x - (r &&& (((r &&& h) >>> 63)*(mid-1)))

def credit (h p q x y : Nat) :=
  let z := less h x y
  (p*x + q*y + (W-p-q)*z) >>> 24

def first (t : Nat) :=
  if t ≤ 148 then 37 else (1000000*(t-90)+1584962)/1584963
def limit (t : Nat) := min 315 (min (t-29) ((t+52)/2+1))
def width (t : Nat) := 2*(limit t-first t)
def guard (t : Nat) := reps (width t+2)*mid
def skip (t : Nat) := first (t+1) - first t
def mask (t : Nat) := (reps (width t)-reps (2*skip t))*(cap-1)
def payment (t : Nat) :=
  let j := first t
  if skip t = 1 then cash 311 j + X*cash 314 j else 0

/-- The first child starts at a, the second at b. Crossings include at most
two adjacent positions beyond the recorded leftmost one. -/
def c0 (q : Nat) := q%16384
def c1 (q : Nat) := (q >>> 14)%16384
def w0 (q : Nat) := (q >>> 28)%2
def w1 (q : Nat) := (q >>> 29)%4
def p0 (q : Nat) := (q >>> 31)%2^24
def p1 (q : Nat) := (q >>> 55)%2^24

def band (f : Nat → Nat) (h c w : Nat) :=
  let a := f c
  if w=0 then a else
  let b := less h a (f (c+1))
  if w=1 then b else less h b (f (c+2))

def update (f : Nat → Nat) (t q : Nat) :=
  let h := guard t
  let x := band f h (c0 q) (w0 q) <<< (128*skip t)
  let y := band f h (c1 q) (w1 q) >>> (128*(1-skip t))
  payment t + (credit h (p0 q) (p1 q) x y &&& mask t)

def node (grid start : Nat → Nat) (t : Nat) : Nat → Nat → Nat
  | 0,c => start c
  | d+1,c => match c with
    | 0 => update (node grid start t d) (t-(d+1)) (grid 0)
    | i+1 => if i+1 < 14336 then update (node grid start t d) (t-(d+1)) (grid (i+1)) else 0

theorem regime : ∀ j < 315, 37 ≤ j →
    first (tick j) = j ∧ first (tick j + 1) = j+1 := by decide +kernel

theorem geometry : ∀ t < 588, 67 ≤ t → first t < limit t ∧
    width t ≤ 128 ∧ first t ≤ first (t+1) ∧ first (t+1) ≤ first t+1 ∧
    limit t ≤ limit (t+1) ∧ limit (t+1) ≤ limit t+1 := by decide +kernel

#print axioms regime
#print axioms geometry
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
