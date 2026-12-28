module
public import D37TwiceBudget

/-! Pass all eight windows through the same count. Time is still a free variable at this cut. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Pool
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open _root_.CollatzLocal _root_.CollatzLocal.Five _root_.CollatzLocal.Narrow.Slide
open _root_.CollatzLocal.Five.Residual
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 70000

structure Flow {s : ℕ} (x : ResidueGroup s) (J : ℕ) (F : ℕ → ℕ → ℂ) : Prop where
  step : ∀ t j, j < J → 2 * F t j = F (t+1) j + turn x t j * F (t+1) (j+1)
  bound : ∀ t j, j ≤ J → ‖F t j‖ ≤ 1

def stopped (J : ℕ) (err : ℕ → ℝ) : ℝ :=
  (∑ t ∈ range 400, ((t.choose (J-1) : ℝ)/2^(t+1))*err t) +
    2*(∑ j ∈ range J, ((400:ℕ).choose j : ℝ)/2^400)

def depth (r i : ℕ) := (PremiumRaw.start r + 1 - i) + 71

def offset (r : ℕ) := PremiumRaw.start r + 72

def span (r t : ℕ) (k : Fin 8) := (Calendar.first k).date - (616 + stop (r+1) + (t+1))

def counts (r : ℕ) (k : Fin 8) :=
  Icc ((Calendar.first k).low - offset r) ((Calendar.first k).high - offset r)

def window (r t : ℕ) : ℝ := (1/8) * ∑ k : Fin 8,
  ((∑ j ∈ counts r k, (span r t k).choose j : ℕ):ℝ) / 2^span r t k

theorem offset_eq {r i : ℕ} (hi : i ≤ PremiumRaw.start r+1) :
    i + depth r i = offset r := by
  unfold depth offset
  omega

#print axioms offset_eq
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Pool
end
