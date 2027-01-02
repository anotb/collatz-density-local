module
public import FanTwinRows
public import FanTwinTable
public import FanTwinSeed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! From the integer tables to estimates at every subsequent date. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000


namespace Tide
namespace Twin
open Forecast Look

namespace LP
abbrev box := _root_.CollatzLocal.TritCube.Path.Fan.Twin.Pack.logical
end LP

def CapLinear := ∀ u v x, x%3 ≠ 0 →
    LP.box u 71 v x ≤ if u then 580064497 else 501518600
def CapQuad := ∀ u v x, x%3 ≠ 0 → Quad.logical u 71 v x ≤ 546051404

theorem valid_of_caps
    (sz : ∀ u t v x, LP.box u t v x ≤ 1073741824 + 3*t)
    (qz : ∀ u t v x, Quad.logical u t v x ≤ 1073741824 + 3*t)
    (L : CapLinear) (Q : CapQuad) : Valid := by
  apply propagate
  intro x hx
  have hl (u v : Bool) : directed diagonal side (sign u) 1 71 v x ≤
      ((if u then 580064497 else 501518600:ℕ):ℝ) := by
    have hs (fl : Bool) (y : ℕ) (hy : y%3 ≠ 0) :
        directed diagonal side (sign u) 1 0 fl y ≤ (LP.box u 0 fl (y%3^16):ℝ) := by
      rw [LP.box,_root_.CollatzLocal.TritCube.Path.Fan.Twin.Pack.logical,
        Nat.mod_mod_of_dvd _ (by decide : 2187 ∣ 3^16)]
      exact linear_seed u fl y hy
    refine (from_table (d:=16) (by decide) (LP.box u) _ _ _ _ hs ?_ (sz u)
        71 v x (by decide) hx).trans (Nat.cast_le.mpr (L u v _ (Tide.Pack.unit_mod (by decide) hx)))
    intro t fl y
    rw [LP.box,_root_.CollatzLocal.TritCube.Path.Fan.Twin.Pack.logical]
    rfl

  have hq (u v : Bool) : directed (squareAt u) cross (1/2) (1/2) 71 v x ≤
      ((546051404:ℕ):ℝ) := by
    have hs (fl : Bool) (y : ℕ) (hy : y%3 ≠ 0) :
        directed (squareAt u) cross (1/2) (1/2) 0 fl y ≤ (Quad.logical u 0 fl (y%3^13):ℝ) := by
      rw [Quad.logical,Nat.mod_mod_of_dvd _ (by decide : 2187 ∣ 3^13)]
      exact quad_seed u fl y hy
    refine (from_table (d:=13) (by decide) (Quad.logical u) _ _ _ _ hs ?_ (qz u)
        71 v x (by decide) hx).trans (Nat.cast_le.mpr (Q u v _ (Tide.Pack.unit_mod (by decide) hx)))
    intro t fl y
    rw [Quad.logical]
    rfl
  constructor
  · have ha := hl true true
    have hb := hl true false
    have hc := hl false true
    have hd := hl false false
    norm_num [directed,sign] at ha hb hc hd
    rw [← le_sub_iff_add_le,abs_le]
    rcases le_total 0 (pair side true 71 x) with he|he
    · rw [abs_of_nonneg he]
      constructor <;> linarith
    · rw [abs_of_nonpos he]
      constructor <;> linarith
  · intro u
    have ha := hq u true
    have hb := hq u false
    norm_num [directed,sign] at ha hb
    rw [add_comm,← le_sub_iff_add_le,abs_le]
    constructor <;> linarith

end Twin

end Tide
#print axioms Tide.Twin.valid_of_caps
end CollatzLocal.TritCube.Path.Fan
end
end
