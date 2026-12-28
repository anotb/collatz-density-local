module
public import D37CurvatureLiteCore
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Bellman

structure Part where
  f : Frame
  e : Nat
  deriving DecidableEq

def frames (ps : List Part) := ps.map Part.f

abbrev Live := List Part → Nat → Nat → Nat → Prop

/-- The prefix has reached absolute bit t in the current part b.
s is the packed state, H the current accumulated offset. -/
structure Machine (M : Live) : Prop where
  quiet : ∀ {b bs t s H}, M (b::bs) t s H → t < b.e →
    M (b::bs) (t+1) s H
  mark : ∀ {b bs t s H i}, M (b::bs) t s H → t < b.e →
    i < b.f.n → used s i < b.f.v →
    M (b::bs) (t+1) (bump s i) (H + 2^t * 3^(12-used s i))
  cut : ∀ {b bs s H}, M (b::bs) b.e s H →
    ∃ K, M bs b.e (next b.f (frames bs) s) K ∧ K % 2^b.e = H % 2^b.e

def Slack (b : Part) (t : Nat) := b.e-t + if b.f.v = 5 then 13 else 23

def Fits (m c p : Nat) : Nat → List Part → Prop
  | t, [] => t=m
  | t, b::bs =>
    t ≤ b.e ∧ b.e ≤ m ∧ m ≤ 3400 ∧ b.f.v ≤ 13 ∧
    (b.f.v=5 → b.e-t=64) ∧
    (1000*c)^2 * Slack b t ≤ (512*p)^2 * den b.f ∧
    Fits m c p b.e bs

#print axioms Machine
#print axioms Fits
end CollatzLocal.Narrow.DensityRoute.Port.Bellman
end
