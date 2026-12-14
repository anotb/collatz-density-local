module

public import Level.Count.Shift.ShiftScale

/-! One active state and its admissible digit changes. -/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay

open Gauss

variable {S : Type}

/-- Bits are processed from least to most significant. -/
inductive Path (edge : S → ℤ → S → Prop) : ℕ → S → S → ℤ → Prop
  | stop (s : S) : Path edge 0 s s 0
  | skip {m s t v} (h : Path edge m s t v) : Path edge (m+1) s t (2*v)
  | take {m s t u v z} (a : edge s v t) (h : Path edge m t u z) :
      Path edge (m+1) s u (v+2*z)

/-- The better one-bit successor always costs at most 1414. Unless it
costs at most 1000, both directed odd moves are available. -/
def Response (edge : S → ℤ → S → Prop) (score : S → ℕ) (s : S) : Prop :=
    ∃ (t : S) (v : ℤ), edge s v t ∧ v % 2 = 1 ∧ score s ≤ score t + 1414 ∧
      (score s ≤ score t + 1000 ∨
        ∃ (u : S) (z : ℤ) (d : ℕ), edge s z u ∧ (v+z)%4 = 0 ∧ d ≤ 661 ∧
          score s ≤ score t + costLo d ∧ score s ≤ score u + costHi d)

def Offers (edge : S → ℤ → S → Prop) (score : S → ℕ) : Prop :=
  ∀ s, 0 < score s → Response edge score s

end CollatzLocal.Narrow.LiftReplay
end
