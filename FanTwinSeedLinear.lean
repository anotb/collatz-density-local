module
public import FanTwinSeedRatio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The two endpoint signs of the linear probe. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin
open _root_.CollatzLocal.TritCube.Path.Fan.Twin.Pack (den den_pos alternate cell)
local notation "sh" => _root_.CollatzLocal.TritCube.Path.Fan.Twin.Pack.side
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

private theorem linear_value (sg flip v u : Bool) (x : ℕ)
    (hy : move x v % 3 ≠ 0) (hz : move (move x v) u %3 ≠ 0) :
    Seed.val (cell sg flip v u (move x v)) =
      (1 + sign sg * diagonal x v u + 1 * sign flip * side x v u)/2 := by
  let y := move x v
  let z := move y u
  let w := alternate z u
  have he :
      Seed.val (cell sg flip v u y) =
        ((sh (!u) z:ℝ) / den z) * ((sh (sg != v) y:ℝ) / den y) +
        ((sh u z:ℝ) / den z) * ((sh flip w:ℝ) / den w) := by
    change (((sh (!u) z * sh (sg != v) y * den w +
      sh u z * sh flip w * den y : ℕ):ℝ) / ((den z * den y * den w : ℕ):ℝ)) = _
    have hy' := Seed.pos y
    have hz' := Seed.pos z
    have hw' := Seed.pos w
    simp only [Nat.cast_add,Nat.cast_mul]
    field_simp
  dsimp only [w,z,y] at he
  have hp := Seed.direct _ _ hz
  have hb := Seed.back _ _ flip hz
  dsimp only at hb
  rw [he,hp.1,hp.2,hb,Seed.edge x v sg hy,diagonal,side,p]
  ring

theorem linear_seed (sg flip : Bool) (x : ℕ) (hx : x%3 ≠ 0) :
    directed diagonal side (sign sg) 1 0 flip x ≤
      (_root_.CollatzLocal.TritCube.Path.Fan.Twin.Pack.seed sg flip (x%2187):ℝ) := by
  have hs : directed diagonal side (sign sg) 1 0 flip (x%2187) =
      directed diagonal side (sign sg) 1 0 flip x :=
    directed_mod2187 (fun a _ _ => a) (fun _ _ b => b) _ _ _ _ hx
  have hy : x%2187%3 ≠ 0 := by omega
  rw [← hs]
  refine Seed.compare (cell sg flip) diagonal side (sign sg) 1 flip _ hy ?_ ?_
  · intro v u y
    exact Nat.mul_pos (Nat.mul_pos (den_pos _) (den_pos _)) (den_pos _)
  · intro v u hv hu
    exact linear_value sg flip v u _ (next_unit hy hv) (next_unit (next_unit hy hv) hu)

#print axioms linear_seed
end CollatzLocal.TritCube.Path.Fan.Tide.Twin
end
end
