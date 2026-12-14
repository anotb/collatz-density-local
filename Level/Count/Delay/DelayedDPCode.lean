module

public import Level.Count.Forecast.SuffixRates

/-!
# Arithmetic for the long delayed rows

Each field occupies 96 bits. The lowest field is depth coordinate 350.
The scaled amounts are in units of two to the power minus 72. A quote
above the sentinel cannot improve a propagated cost.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Long

def unit : Nat := 2 ^ 72
def radix : Nat := 2 ^ 96
def half : Nat := 2 ^ 95
def copies : Nat := (radix ^ 1024 - 1) / (radix - 1)

def pack (f : Nat → Nat) : Nat → Nat → Nat
  | 0, off => f off
  | d + 1, off => pack f d off + (pack f d (off + 2 ^ d) <<< (96 * 2 ^ d))

def read (x i : Nat) := (x >>> (96 * i)) % radix

def mean (x : Nat) : Nat :=
  ((x + (x >>> 96) + copies) >>> 1) &&& ((half - 1) * copies)

def smaller (x y : Nat) : Nat :=
  let mask := half * copies
  let t := ((mask + x - y) &&& mask) / half
  x + y - (y + (x &&& ((half - 1) * t)) - (y &&& ((half - 1) * t)))

def num (d : Nat) : Nat :=
  17150 ^ min d 1 * 12460 ^ min (d - 1) 14 *
    10695 ^ min (d - 15) 70 * 10185 ^ min (d - 85) 350

def den (d : Nat) : Nat := 10000 ^ min d 435

def initial (i : Nat) : Nat :=
  let x := 350 + i
  let d := if x ≤ 899 then min 435 (909 - x) else 10
  unit * den d * 2037 ^ (x - 899) / (num d * 2000 ^ (x - 899)) + 1

def kilo : Nat := pack initial 10 0

def eligible (M x : Nat) : Bool := decide (650 ≤ x + M / 2 ∧ x + M / 2 ≤ 920)

def premium (q M x : Nat) :=
  Suffix.base M x + (22 * q * Suffix.drift M x * 3 ^ (x - 900) * 2 ^ (M - 16)) /
    (700 * 3 ^ (900 - x)) + 1

def quote (q M i : Nat) : Nat :=
  let x := 350 + i
  if eligible M x then min (half - 1) (premium q M x) else half - 1

def event (M : Nat) : Bool := decide (28 ≤ M ∧ M ≤ 532 ∧ (M - 28) % 18 = 0)

def step (q M x : Nat) : Nat :=
  if event M then smaller (mean x) (pack (quote q M) 10 0) else mean x

def depth (u : Nat) : Nat := 200 * (u + 1) / 317 + 1

def level (u : Nat) : Nat :=
  if u = 300 then 225 else
  if u = 301 ∨ u = 303 ∨ u = 306 ∨ u = 308 ∨ u = 311 ∨ u = 674 then 332 else 600

def test (q M x : Nat) : Bool :=
  let u := M - 16
  let d := depth u
  let y := read x (550 - d)
  if 316 ≤ M ∧ M ≤ 847 ∧ level u = q then
    decide (100 * 3 ^ d ≤ q * 2 ^ u ∧
      (1000 * y) ^ 2 * (num (d + 9) ^ 2 * max (d + 9) 435 ^ 5) ≤
      (999 * unit) ^ 2 * (den (d + 9) ^ 2 * 435 ^ 5))
  else true

def run (q : Nat) : Nat → Nat → Nat → Nat × Bool
  | 0, _, x => (x, true)
  | d + 1, M, x =>
    let y := step q (M + 1) x
    if test q (M + 1) y then run q d (M + 1) y else (0, false)

inductive Recorded (q : Nat) : Nat → Nat → Prop
  | first : Recorded q 0 kilo
  | next {M x y : Nat} (d : Nat) (old : Recorded q M x)
      (ok : run q d M x = (y, true)) : Recorded q (M + d) y

def Completed (q n : Nat) : Prop := ∃ y, Recorded q n y

end CollatzLocal.Narrow.Delayed.Long
end
