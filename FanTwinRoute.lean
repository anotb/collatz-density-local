module
public import FanGaleTurn
public import FanGaleEndWeight
public import FanTwinClose
import Mathlib.Data.Rat.Cast.Order

/-! Two clocked sweeps with intermediate observations, extending a 3762-trit basis to the source depth. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Gate.Code.Fresh
open Finset _root_.CollatzLocal.Five CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 4200000
set_option exponentiation.threshold 1000000
open _root_.CollatzLocal.TritCube.Path
open _root_.CollatzLocal.TritCube.Path.Fan


theorem twin8271 [Tide.Pack.HighBounds] (hv : Tide.Twin.Valid) {goal : ℕ → Prop}
    (h : Progress goal 3762 4825 1671 4899 118 22 (1/2^74)) :
    Progress goal 8271 6431 6323 8661 7296 239 (1/2^338) := by
  obtain ⟨B,hb,ho⟩ := h
  have hd : (fraction 3762 B : ℝ) ≤ 1/2^74 := by
    have h := (Rat.cast_le (K:=ℝ)).mpr hb
    push_cast at h
    exact h
  rw [proportion] at hd
  refine galeRotateTight (l:=8269) (t:=13107) (k:=4650) (u:=7145) (z:=226) (F:=1573) (dA:=338) ho
    (by decide +kernel) (by decide +kernel) ?_ (by decide)
  exact Tide.Twin.win8269 hv (fun _ hx => Tide.Gale.endWeight hx (by decide)) hd

theorem twin17757 [Tide.Pack.HighBounds] (hv : Tide.Twin.Valid) {goal : ℕ → Prop}
    (h : Progress goal 8271 6431 6323 8661 7296 239 (1/2^338)) :
    Progress goal 17757 9679 15988 16932 22362 513 (1/2^2163) := by
  obtain ⟨B,hb,ho⟩ := h
  have hd : (fraction 8271 B : ℝ) ≤ 1/2^338 := by
    have h := (Rat.cast_le (K:=ℝ)).mpr hb
    push_cast at h
    exact h
  rw [proportion] at hd
  refine galeRotateTight (l:=17755) (t:=28142) (k:=9663) (u:=15033) (z:=283) (F:=3215) (dA:=2163) ho
    (by decide +kernel) (by decide +kernel) ?_ (by decide)
  exact Tide.Twin.win17755 hv (fun _ hx => Tide.Gale.endWeight hx (by decide)) hd

#print axioms twin8271
#print axioms twin17757
end
end CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Gate.Code.Fresh
end
