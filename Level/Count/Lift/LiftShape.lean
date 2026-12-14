module

public import Level.Count.Lift.LiftSlot
public import Level.Count.Header.HeaderLabels
public import Level.Count.Selection.ProfileInterval
public import Mathlib.Data.Int.ModEq

/-! The requirements of the two binary windows, before carry correction. -/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay

open Gauss Finset

def period (p : Profile) := 2 ^ p.width * 3 ^ (p.steps + 1)

def highAllowance (p : Profile) := if p.wide = 0 then 27606 else 10540434

def lowAllowance (p : Profile) := if p.wide = 0 then 186 else 154000

/-- The entire upper reference A is common to every move at a fixed j. -/
structure HighShape (p : Profile) (x y D j : ℕ) (u : ℤ) (A : ℕ) : Prop where
  divisible : 2 ^ p.width ∣ A
  residue : A + highCount p j * (3 ^ p.steps * y) ≡
    highCount p j * (2 ^ D * x) [MOD 3 ^ (p.steps + 1)]
  moves : ∀ v : ℝ, 0 ≤ v → 1000 * v * sigma (highWidth p) ≤ (upperRadius p j : ℝ) →
    ∀ slots : List ℕ, slots.length = highCount p j →
      ∃ R : ℕ → ℕ → Prop, Expands (shift v) (range (2 ^ highWidth p)) R ∧
        ∀ s < 2 ^ highWidth p, ∀ t < 2 ^ highWidth p, R s t →
          ∃ H Z : ℕ, Readings p.steps x y D p.duration slots H ∧
            H ≡ 2 ^ lowWidth p * Z [MOD 2 ^ p.width] ∧
            (s : ℤ) + u * Z ≡ t [ZMOD 2 ^ highWidth p] ∧
            A ≤ H + highCount p j * period p ∧
            H ≤ A + period p * highAllowance p

/-- The lower window fixes the slot labels passed to the upper window. -/
def LowMove (p : Profile) (x y D j : ℕ) (u : ℤ) (a b : ℕ) : Prop :=
  ∃ (low high : List ℕ) (H : ℕ), low.length + j = lowTotal p ∧
    high.length = highCount p j ∧ (low ++ high).Perm ((p.copies id).drop 2) ∧
    Readings p.steps x y D p.duration low H ∧
    (a : ℤ) + u * H ≡ b [ZMOD 2 ^ lowWidth p] ∧
    H ≤ low.length * (period p * lowAllowance p)

def LowShape (p : Profile) (x y D : ℕ) (u : ℤ) : Prop :=
  ∀ (j : ℕ), j ≤ lowTotal p → ∀ c : ℝ, 0 ≤ c → Lower p j c →
    Expands (shift c) (range (2 ^ lowWidth p)) (LowMove p x y D j u)

end CollatzLocal.Narrow.LiftReplay
end
