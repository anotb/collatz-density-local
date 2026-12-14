module

public import Level.Count.Arc.ArcAtlas
public import Level.Count.Delay.DelayedChord

/-!
# Interpolated rows for small delays

One row keeps the two endpoint values of each partial sum in units of
2⁻⁴⁸ together with an error valid on the whole dyadic interval.  The
binary digit of the lift first matters in the update at time u.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Short
open ArcInteger

def D : ℕ := R48

structure State where
  lo : Column.Pair ℤ
  hi : Column.Pair ℤ
  err : ℕ

def zero : State := ⟨⟨0,0⟩, ⟨0,0⟩, 0⟩
def initial : State := ⟨⟨D,0⟩, ⟨D,0⟩, 0⟩

def radius (b : State) : ℕ := max (Column.length b.lo) (Column.length b.hi)
def gap (b : State) : ℕ := Column.length ⟨b.hi.x - b.lo.x, b.hi.y - b.lo.y⟩

def chord (x y m r : ℕ) : ℕ :=
  min (2*m) ((x*x*m + 2*min (2*y) x*y*r) / (8*y*y) + 1)

def debt (l t k : ℕ) (a b : State) : ℕ :=
  (a.err + b.err + chord (44*3^k) (7*2^(l+t+1)) (radius b) (gap b) +
    32 * radius b / D + 6) / 2

def phase (i l t k : ℕ) : Column.Pair ℤ :=
  Trace.xy (phasePoint (i*3^k) (2^(l+t+1)))

def step (i l t j : ℕ) (a b : State) : State :=
  ⟨Column.child a.lo b.lo (phase i l t (j-1)),
   Column.child a.hi b.hi (phase (i+1) l t (j-1)),
   debt l t (j-1) a b⟩

def advance (i l t : ℕ) (row : ℕ → State) (j : ℕ) : State :=
  step i l t j (if j ≤ t then row j else zero) (if j = 0 then zero else row (j-1))

def «prefix» (i l : ℕ) : ℕ → ℕ → State
  | 0 => fun _ => initial
  | t+1 => advance i l t («prefix» i l t)

/-- The final update uses the odd digit at position u in the dyadic lift. -/
def last (i l u : ℕ) : ℕ → State :=
  advance (i + 2^(l+u)) l u («prefix» i l u)

noncomputable section

def val (a : Column.Pair ℤ) : ℂ := value D (Column.asPoint a 0)
def interp (p : ℝ) (a : State) := blend p (val a.lo) (val a.hi)
def width (a : State) := (a.err : ℝ) / D

end
end CollatzLocal.Narrow.Delayed.Short
end
