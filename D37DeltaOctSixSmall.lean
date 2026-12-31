module
public import D37DeltaOctSixSum
public import D37DeltaOctSixInterp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Interpolate the endpoint certificates across all moderate tilts. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct.Six
open Real Finset Tilt
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem moderate {l h : ℝ} (hl : 0 ≤ l) (hu : l ≤ 1) (hh : 0 ≤ h)
    (hh' : h ≤ 0.06) (t : ℕ → ℝ) (ht : ∀ i < 8, |t i| ≤ 1)
    (hc : (∑ i ∈ range 8, |t i|) ≤ 5) (tags : Counts t) :
    ∃ m : ℝ, (∑ i ∈ range 8, ((t i - m)^2 - 0.60) * w l h (t i)) ≤ 0 := by
  let u := 2*log 1.30
  let v := 2*log 1.65
  have z₀ : exp (0/2) = 1 := by rw [zero_div,exp_zero]
  have z₁ : exp (u/2) = 1.30 := by
    rw [show u/2 = log 1.30 by unfold u; ring, exp_log (by norm_num)]
  have z₂ : exp (v/2) = 1.65 := by
    rw [show v/2 = log 1.65 by unfold v; ring, exp_log (by norm_num)]
  have hu₀ : 0 ≤ u := mul_nonneg (by norm_num) (log_nonneg (by norm_num))
  have hv : 1 ≤ v := by
    apply exp_le_exp.mp
    rw [← add_halves v,exp_add,z₂]
    linarith only [Real.exp_one_lt_d9]
  have hv₀ := le_trans (by norm_num : (0:ℝ) ≤ 1) hv
  obtain ⟨hp,_,_,hn,hboth⟩ := tags
  by_cases hp₁ : (up t).card = 1
  · rcases le_total l u with hl' | hl'
    · exact ⟨-0.100, interpolate t hl hl'
        (row0.deliver le_rfl hh hh' z₀ ht hc hp₁ hn)
        (row1.deliver hu₀ hh hh' z₁ ht hc hp₁ hn)⟩
    exact ⟨0.08, interpolate t hl' (hu.trans hv)
      (row2.1.deliver hu₀ hh hh' z₁ ht hc hp₁ hn)
      (row3.deliver hv₀ hh hh' z₂ ht hc hp₁ hn)⟩
  by_cases hp₂ : (up t).card = 2
  · have hn₂ : (down t).card ≤ 2 := by
      rcases le_total (down t).card 2 with h₀ | h₀
      · exact h₀
      exact (hboth hp₂.ge h₀).2.le
    rcases le_total l u with hl' | hl'
    · exact ⟨0.08, interpolate t hl hl'
        (row4.deliver le_rfl hh hh' z₀ ht hc hp₂ hn₂)
        (row2.2.deliver hu₀ hh hh' z₁ ht hc hp₂ hn₂)⟩
    exact ⟨0.20, interpolate t hl' (hu.trans hv)
      (row5.deliver hu₀ hh hh' z₁ ht hc hp₂ hn₂)
      (row6.1.deliver hv₀ hh hh' z₂ ht hc hp₂ hn₂)⟩
  have hp₃ : 3 ≤ (up t).card := by omega
  have hn₁ : (down t).card ≤ 1 := by
    by_contra h₁
    exact hp₂ (hboth (by omega) (by omega)).1
  exact ⟨0.20, interpolate t hl (hu.trans hv)
    (row7.deliver le_rfl hh hh' z₀ ht hc hp₃ hn₁)
    (row6.2.deliver hv₀ hh hh' z₂ ht hc hp₃ hn₁)⟩

#print axioms moderate
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct.Six
end
end
