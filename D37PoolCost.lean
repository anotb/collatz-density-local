module
public import D37PoolBank
public import D37PoolTail

/-! Convert a finite integer invoice into the upper bound for an individual window multiplier. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Pool
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open _root_.CollatzLocal _root_.CollatzLocal.Five _root_.CollatzLocal.Narrow.Slide
open _root_.CollatzLocal.PoolRaw
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 70000


variable {r d b c z u v : ℕ} {x a p : ℝ}

theorem cpos : (0:ℝ) < C := by norm_num [C]
theorem lpos : (0:ℝ) < L := by norm_num [L]

theorem margin (c b : ℕ) (hl : (z:ℝ) ≤ C*x) (hu : C*x ≤ (z:ℝ)+8) :
    ‖(x:ℂ) - (((c:ℝ)/C:ℝ):ℂ)‖ ≤ (b:ℝ)/C + (excess c b z:ℝ)/C := by
  have h₁ : (c:ℝ) ≤ (excess c b z:ℝ)+(z+b:ℝ) := by
    exact_mod_cast (show c ≤ excess c b z + (z+b) by unfold excess; omega)
  have h₂ : (z:ℝ)+8 ≤ (excess c b z:ℝ)+(c+b:ℝ) := by
    exact_mod_cast (show z+8 ≤ excess c b z + (c+b) by unfold excess; omega)
  rw [← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs,abs_le]
  have hp := cpos
  constructor
  · field_simp
    linarith only [h₁,hl]
  field_simp
  linarith only [h₂,hu]

theorem combine {t q w : ℕ}
    (ha : L*b*t + 10^10*w ≤ u * (L*C))
    (hb : c*q ≤ v*C)
    (hp : 0≤p) (hx : x ≤ p*((q:ℝ)/10^10))
    (hs : a ≤ (c:ℝ)/C*x + b/(C:ℝ)*(t/10^10) + w/(L*(C:ℝ))) :
    10^10*a ≤ (u:ℝ)+(v:ℝ)*p := by
  have h0 := cpos
  have h1 := lpos
  have e : (L:ℝ)*b*t + 10^10*w ≤ u*(L*(C:ℝ)) := by exact_mod_cast ha
  have f : (c:ℝ)*q ≤ (v:ℝ)*C := by exact_mod_cast hb
  have h₂ : 10^10*(b/(C:ℝ)*(t/10^10)+w/(L*(C:ℝ))) ≤ u := by
    field_simp
    linarith only [e]
  have h₃ : 10^10*((c:ℝ)/C*x) ≤ v*p := by
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ)≤c/(C:ℝ))) (by positivity)).trans ?_
    field_simp
    linarith only [mul_le_mul_of_nonneg_right f hp]
  linarith only [hs,h₂,h₃]

#print axioms margin
#print axioms combine
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Pool
end
