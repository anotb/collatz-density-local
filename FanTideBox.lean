module
public import FanTideDefs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Upper endpoints with both signs on the odd moments. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000


namespace Tide

structure Box (j x : ℕ) (a b c d e : ℝ) : Prop where
  first : moment 1 j x ≤ a
  nfirst : -moment 1 j x ≤ b
  nsecond : -moment 2 j x ≤ c
  third : moment 3 j x ≤ d
  nthird : -moment 3 j x ≤ e

end Tide
#print axioms Tide.Box
end CollatzLocal.TritCube.Path.Fan
end
end
