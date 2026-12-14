module

public import Level.Count.Selection.ProfileRule
public import Level.Count.Selection.ProfilePrice

/-!
# Exact tests for a window assignment

Each offer in a profile supplies two nonnegative axis intercepts,
a prefix layout and up to four suffix intervals. The outer cover test
uses adjacent rectangles. The inner test checks an arc against a
horizontal or diagonal line using the relevant endpoint or tangent.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Gauss.Cover

open LiftReplay

def regular (p : Profile) : Bool :=
  decide (p.wide ≤ 1 ∧ highWidth p < p.width ∧ lowWidth p ≤ 9000 ∧
    (p.short = 3 ∨ p.short = 4) ∧ (lowTotal p ≤ if p.wide = 0 then 18 else 12) ∧
    p.mult 4 = 0 ∧ 0 < lowTotal p ∧ 0 < p.shift)

def each (n : ℕ) (f : ℕ → Bool) := checkBelow (fun i => f (i + 1)) n

def fits (p : Profile) (j : ℕ) (a : Layout) : Bool :=
  decide (1 ≤ a.groups ∧ a.groups ≤ 3 ∧
    (a.cap = 0 ∨ (p.wide = 0 ∧ a.cap = 10) ∨ (p.wide = 1 ∧ (a.cap = 17 ∨ a.cap = 18))) ∧
    a.x 0 = 0 ∧ a.x a.groups + a.suffix = lowWidth p ∧
    prefixTotal a.keep a.groups + j = lowTotal p) &&
  each a.groups (fun i => decide (a.x (i - 1) < a.x i ∧ a.keep i ≤ p.mult i ∧
    lowWidth p - a.x (i - 1) ≤ 107 * p.lag i))

def tight (c W r : ℕ) := decide ((1000 * c) ^ 2 * W ≤ (1024 * r) ^ 2)

def width (a : Layout) (i : ℕ) := a.x i + 23 * i

def plain (p : Profile) (a : Layout) (c : ℕ) : Bool :=
  each a.groups fun i =>
    let r := prefixTotal (fun k => radius (a.keep k) (ordinary p)) i
    let d := 1414 * (i - 1)
    decide (d ≤ r) && tight c (width a i) (r - d)

/-- The last h rows receive the ordinary capacity. -/
def late (a : Layout) (h i : ℕ) :=
  min (a.keep i) (h - (prefixTotal a.keep a.groups - prefixTotal a.keep i))

def net (a : Layout) (p : Profile) (h i : ℕ) := a.budget p (late a h) i - 1414 * i

def endpoint (a : Layout) (p : Profile) (h : ℕ) :=
  min (a.reserve p (late a h)) (net a p h a.groups)

def ellipse (c W L r y : ℕ) :=
  decide ((1000 * c) ^ 2 * W * L ≤ 1024 ^ 2 * (r ^ 2 * L + y ^ 2 * W))

def diagonal (c W L r y : ℕ) : Bool :=
  if y * (W + L) ≤ r * L then tight c (W + L) r else ellipse c W L (r - y) y

def interval (p : Profile) (a : Layout) (c y h : ℕ) : Bool :=
  decide (y ≤ endpoint a p h) &&
    each a.groups fun i =>
      let W := width a i
      let L := a.suffix + 23
      let r := net a p h i
      decide (1414 * i ≤ a.budget p (late a h) i) &&
        if i = a.groups then diagonal c W L r y else ellipse c W L r y

def plan (p : Profile) (a : Layout) (c : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, y => tight c (a.suffix + 23) y
  | n + 1, word, y =>
    let h := word % 32
    tight c (a.suffix + 23) y ||
      (interval p a c y h && plan p a c n (word >>> 5) (endpoint a p h))

def decode (w : ℕ) : Layout where
  groups := bits w 26 2
  cap := bits w 28 5
  x := fun i => if i = 0 then 0 else bits w (33 + 13 * (i - 1)) 13
  keep := fun i => bits w (72 + 5 * (i - 1)) 5

def cut (w : ℕ) := bits w 0 13
def height (w : ℕ) := bits w 13 13

def row (p : Profile) (j w : ℕ) : Bool :=
  let a := decode w
  let c := cut w
  tight (height w) (highScale p) (upperRadius p j) &&
    (decide (c = 0) || (fits p j a &&
      if a.cap = 0 then plain p a c else plan p a c 4 (w >>> 87) 0))

def entry (u j : ℕ) := bits u (4 + 108 * j) 108

def cover (p : Profile) (u : ℕ) : Bool :=
  let J := u % 16
  decide (J ≤ lowTotal p ∧ highCount p J ≤ highMax p ∧
    p.shift ≤ cut (entry u 0) ∧ p.shift ≤ height (entry u J)) &&
    checkBelow (fun j => row p j (entry u j)) (J + 1) &&
    each J (fun j => decide (p.shift ^ 2 ≤ cut (entry u j) ^ 2 + height (entry u (j - 1)) ^ 2))

def test (w u : ℕ) : Bool := regular (unpackProfile w) && cover (unpackProfile w) u

def scan (words : ℕ) (offers : ℕ → ℕ) (offset count : ℕ) : Bool :=
  checkBelow (fun i => test (bits words (72 * (offset + i)) 72) (offers (offset + i))) count

end CollatzLocal.Narrow.Gauss.Cover
end
