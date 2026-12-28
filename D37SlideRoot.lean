module
public import D37SlideRaw
public import D37NoiseUnit

/-! Two rational supports under the radical save enough in the narrow
band at depth 1181. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Hulls
open Finset _root_.CollatzLocal
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 6000

theorem slope_down {h z u c : ℝ} (hh : 0 ≤ h) (hz : 0 ≤ z) (hu : 0 < u)
    (hc : u ≤ c) : slope c h z ≤ slope u h z := by
  have hc' := hu.trans_le hc
  have e (y : ℝ) (hy : 0 < y) :
      slope y h z = (√(h/y^2) + √(h/y^2+z/y))^2 := by
    have he : h/y^2+z/y = (h+z*y)/y^2 := by field_simp
    rw [slope,he,Real.sqrt_div hh,Real.sqrt_div (by positivity : 0 ≤ h+z*y),
      Real.sqrt_sq hy.le,← add_div,div_pow]
  rw [e c hc',e u hu]
  have ht := div_le_div_of_nonneg_left hh (by positivity : 0 < u^2)
    (pow_le_pow_left₀ hu.le hc 2)
  exact pow_le_pow_left₀ (by positivity) (add_le_add (Real.sqrt_le_sqrt ht)
    (Real.sqrt_le_sqrt (add_le_add ht (div_le_div_of_nonneg_left hz hu hc)))) _

theorem below_radical {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    4*x + y + min (4*x) (y/2) ≤ (√x + √(x+y))^2 := by
  let q := min (4*x) (y/2)
  have hq : 0 ≤ q := le_min (by positivity) (by positivity)
  have ha : q ≤ 4*x := min_le_left _ _
  have hb : q ≤ y/2 := min_le_right _ _
  have ht : 2*x+q ≤ 2*√x*√(x+y) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt hx,Real.sq_sqrt (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right ha hq,mul_le_mul_of_nonneg_right hb hx]
  change 4*x+y+q ≤ _
  nlinarith only [ht,Real.sq_sqrt hx,Real.sq_sqrt (by positivity : 0 ≤ x+y)]

theorem tally_floor {c : ℕ} (hc : 0 < c) (a b : ℕ) {v : ℝ} (hv : 0 < v)
    (ht : v ≤ c/1000) :
    (500:ℝ)*SlideRaw.low c a b / ((c:ℝ)^2 * 2^80) ≤ slope v a b / 2^80 := by
  have hc' : 0 < (c:ℝ) := by positivity
  rw [← div_div]
  refine div_le_div_of_nonneg_right (le_trans ?_ (slope_down (Nat.cast_nonneg a)
    (Nat.cast_nonneg b) hv ht)) (by positivity)
  rw [slope]
  have h := below_radical (Nat.cast_nonneg (α:=ℝ) a)
    (by positivity : (0:ℝ) ≤ (b:ℝ)*(c/1000))
  refine le_trans ?_ (div_le_div_of_nonneg_right h (sq_nonneg _))
  have hm : (min (8000*a) (c*b):ℕ) ≤ 8000*a := min_le_left _ _
  have hn : (min (8000*a) (c*b):ℕ) ≤ c*b := min_le_right _ _
  have hp : ((min (8000*a) (c*b):ℕ):ℝ) ≤ 8000*(a:ℝ) := by exact_mod_cast hm
  have hq : ((min (8000*a) (c*b):ℕ):ℝ) ≤ (c:ℝ)*b := by exact_mod_cast hn
  rw [div_pow,div_div_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  unfold SlideRaw.low
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rcases le_total (4*(a:ℝ)) (b*(c/1000)/2) with he|he
  · rw [min_eq_left he]
    linarith only [hp]
  rw [min_eq_right he]
  linarith only [hq]

#print axioms slope_down
#print axioms below_radical
#print axioms tally_floor
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Hulls
end
