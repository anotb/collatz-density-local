module
public import D37LiteCore
public import D37Normal
public import Level.Five.GateNarrowLiftSum
public import Level.Five.GateNarrowProfileCyclic

/-! A mask expansion at the recorded lengths is sufficient for the
arithmetic growth law. The common word width depends on the old depth. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Lite

open Finset _root_.CollatzLocal.Narrow.LiftReplay
open scoped Pointwise

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

def mWidth (n : ℕ) := (317*n+6199)/200
def slot (p j : ℕ) := if j < terms p then j else 0
def degree (p : ℕ) := 13 * rank p
def clock (p j : ℕ) := 78*rank p+12*lag p (slot p j)
def num (p j : ℕ) := if j < terms p then mult p j else 0
def model (p : ℕ) : Profile where
  wide := rank p - 1
  width := mWidth (old p)
  short := num p 0
  shift := shift p
  mult := num p
  lag := lag p
def meshData : Data where
  profiles := 2048
  profile i := model i
  points := 8192
  lo := Normal.lower
  hi := Normal.upper

def Proper (p : ℕ) :=
  1 ≤ terms p ∧ terms p ≤ 5 ∧ 2 ≤ mass p ∧
    mass p = wsum p (fun _ => 1) (terms p)

noncomputable def pile (p n i a : ℕ) (y : ℕ → ℕ) : Finset (RingAt n) :=
  ((model p).copies (fun j => masks n (degree p) (clock p j) i a (y j))).sum

/-- The finite geometric input for a single profile. -/
def Encoded (p : ℕ) : Prop :=
  ∀ i : ℕ, i=1 ∨ i=2 → ∀ a < 3^(degree p),
    ∃ y : ℕ → ℕ, (∀ j, y j = 1 ∨ y j = 2) ∧
      ∃ (R : ℕ → ℕ → Prop) (u d : RingAt (old p)), IsUnit u ∧
        Gauss.Expands (Gauss.shift ((shift p : ℝ)/512)) (range (2^(mWidth (old p)))) R ∧
        Gauss.Encodes (mWidth (old p)) (pile p (old p) i a y) R u d

#print axioms pile
#print axioms Encoded

end CollatzLocal.Narrow.DensityRoute.Port.Lite
end
