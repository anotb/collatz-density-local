module
public import D37SummitMove
public import D37Lite

/-! A rank-thirteen extension can start in a column 24 positions
longer than its nominal share. One spare position is enough. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Summit
open Finset _root_.CollatzLocal.Five _root_.CollatzLocal.Fold CollatzPosDens.Level.FixedTime
open Lite (Advance)
set_option maxHeartbeats 3600000
set_option maxRecDepth 11000
set_option exponentiation.threshold 500000

def Cell (G : Finset ℕ) (q k b d : ℕ) : Prop :=
  Deficit G (q+50) (13*k) (60*k+8*b) d

theorem advance (G : Finset ℕ) (q : ℕ) : Advance (Cell G q) := by
  intro u a z k b d h hu ha hd
  have h₀ : Cell G q u (b+3*(k-u)) d := Deficit.mono h (by omega) (by omega) hd
  clear h ha hd
  induction k, hu using Nat.le_induction generalizing b with
  | base => simpa using h₀
  | succ k hk ih =>
    have hs : Cell G q u (b + 3 + 3*(k-u)) d := by
      rwa [show b+3+3*(k-u) = b+3*(k+1-u) by omega]
    have hm := Opening.grow every (by omega : 0 < q+50) (ih (b:=b+3) hs)
    unfold Cell
    rw [Nat.mul_succ 13 k]
    exact hm.mono (by omega) (by omega) le_rfl

#print axioms advance
end CollatzLocal.Narrow.DensityRoute.Port.Summit
end
