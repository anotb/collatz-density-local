module

public import Level.Count.Arc.ArcPhase
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Quadratic interpolation along a unit circle

Doubling the angle improves a uniform bound for the Taylor remainder.
The coefficient approaches one half, giving a bound without a radius
restriction on either end of the interpolated interval.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed
noncomputable section

def blend (p : ℝ) (x y : ℂ) : ℂ := ((1 - p : ℝ) : ℂ) * x + (p : ℂ) * y
def mixR (p x y : ℝ) : ℝ := (1 - p) * x + p * y

private def rem (x : ℝ) : ℂ := circle x - 1 - Complex.I * x

private theorem rem_step (x : ℝ) :
    ‖rem x‖ ≤ 2 * ‖rem (x / 2)‖ + (x / 2) ^ 2 := by
  have he : rem x = 2 * rem (x / 2) + (circle (x / 2) - 1) ^ 2 := by
    have hh : circle x = circle (x / 2) ^ 2 := by
      rw [circle, circle, sq, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add,
        add_halves]
    rw [rem, hh, rem]
    push_cast
    ring
  have hn : ‖circle (x / 2) - 1‖ ≤ |x / 2| := by
    rw [← Real.norm_eq_abs]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_ofNat, norm_pow]
  exact add_le_add le_rfl ((pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (sq_abs _))

private theorem rem_aux (n : ℕ) (x : ℝ) :
    ‖rem x‖ ≤ x ^ 2 / 2 + (1 / 2) ^ n * (2 * x ^ 2) := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, one_mul, rem, circle]
    have hn : ‖Complex.I * (x : ℂ)‖ = |x| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rcases le_or_gt |x| 1 with h | h
    · refine (Complex.norm_exp_sub_one_sub_id_le (hn.trans_le h)).trans ?_
      rw [hn, sq_abs]
      nlinarith only [sq_nonneg x]
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖Complex.exp (Complex.I * x) - 1‖ ≤ |x| := by
      rw [← Real.norm_eq_abs]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
    rw [hn]
    nlinarith only [h1, mul_nonneg (abs_nonneg x) (sub_nonneg.mpr h.le), sq_abs x,
      sq_nonneg x]
  | succ n ih =>
    refine (rem_step x).trans ((add_le_add
      (mul_le_mul_of_nonneg_left (ih (x / 2)) (by norm_num)) le_rfl).trans_eq ?_)
    rw [pow_succ]
    ring

private theorem rem_le (x : ℝ) : ‖rem x‖ ≤ x ^ 2 / 2 := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (show 0 < ε / (1 + 2 * x ^ 2) by positivity) (show (1:ℝ) / 2 < 1 by norm_num)
  refine (rem_aux n x).trans (add_le_add le_rfl ?_)
  refine le_trans ?_ ((lt_div_iff₀ (by positivity : 0 < 1 + 2 * x ^ 2)).mp hn).le
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

variable {p : ℝ}

theorem blend_norm (hp : 0 ≤ p) (hp' : p ≤ 1) (x y : ℂ) :
    ‖blend p x y‖ ≤ mixR p ‖x‖ ‖y‖ := by
  rw [blend, mixR]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp'), abs_of_nonneg hp]

theorem blend_le (hp : 0 ≤ p) (hp' : p ≤ 1) {x y : ℂ} {c : ℝ}
    (hx : ‖x‖ ≤ c) (hy : ‖y‖ ≤ c) : ‖blend p x y‖ ≤ c := by
  refine (blend_norm hp hp' x y).trans ?_
  rw [mixR]
  nlinarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hp'),
    mul_le_mul_of_nonneg_left hy hp]

theorem circle_chord (hp : 0 ≤ p) (hp' : p ≤ 1) (x y : ℝ) :
    ‖circle (mixR p x y) - blend p (circle x) (circle y)‖ ≤
      p * (1 - p) * (y - x) ^ 2 / 2 := by
  let z := mixR p x y
  have aux (w : ℝ) : circle z * rem (w - z) =
      circle w - circle z - circle z * Complex.I * ((w - z : ℝ) : ℂ) := by
    have h : circle z * circle (w - z) = circle w := by
      rw [circle, circle, circle, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add,
        add_sub_cancel]
    rw [rem, mul_sub, mul_sub, h, mul_one, mul_assoc]
  have he : circle z - blend p (circle x) (circle y) =
      -(circle z * blend p (rem (x - z)) (rem (y - z))) := by
    rw [blend, blend, mul_add (circle z), mul_left_comm (circle z),
      mul_left_comm (circle z) (p : ℂ), aux, aux]
    unfold z mixR
    push_cast
    ring
  change ‖circle z - _‖ ≤ _
  rw [he, norm_neg, norm_mul, show ‖circle z‖ = 1 from Complex.norm_exp_I_mul_ofReal _,
    one_mul]
  refine (blend_norm hp hp' _ _).trans ?_
  rw [mixR]
  refine (add_le_add (mul_le_mul_of_nonneg_left (rem_le _) (sub_nonneg.mpr hp'))
    (mul_le_mul_of_nonneg_left (rem_le _) hp)).trans_eq ?_
  unfold z mixR
  ring

def chordError (d A B : ℝ) := min (2 * A) (d ^ 2 / 8 * A + min 2 d / 4 * B)

/-- Here d bounds the full angular width and B bounds the endpoint difference. -/
theorem product_chord (hp : 0 ≤ p) (hp' : p ≤ 1) {x y d A B : ℝ}
    (hw : |y - x| ≤ d) {a b : ℂ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ A) (hd : ‖b - a‖ ≤ B) :
    ‖circle (mixR p x y) * blend p a b -
      blend p (circle x * a) (circle y * b)‖ ≤ chordError d A B := by
  have hz (v : ℝ) : ‖circle v‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hm := blend_le hp hp' ha hb
  refine le_min ?_ ?_
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, hz, one_mul, two_mul]
    exact add_le_add hm (blend_le hp hp' (by rwa [norm_mul, hz, one_mul])
      (by rwa [norm_mul, hz, one_mul]))
  have hq : p * (1 - p) ≤ 1 / 4 := by nlinarith only [sq_nonneg (p - 1 / 2)]
  have ht : ‖circle (mixR p x y) - blend p (circle x) (circle y)‖ ≤ d ^ 2 / 8 := by
    refine (circle_chord hp hp' x y).trans ?_
    have hx : (y - x) ^ 2 ≤ d ^ 2 :=
      (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hw _)
    linarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg (y - x)), hx]
  have hc : ‖circle x - circle y‖ ≤ min 2 d := by
    rw [norm_sub_rev]
    refine le_min ((norm_sub_le _ _).trans ?_) ((circle_sub_le _ _).trans hw)
    rw [hz, hz]
    norm_num
  have id : circle (mixR p x y) * blend p a b -
      blend p (circle x * a) (circle y * b) =
      (circle (mixR p x y) - blend p (circle x) (circle y)) * blend p a b +
      ((p * (1 - p) : ℝ) : ℂ) * (circle x - circle y) * (b - a) := by
    unfold blend
    push_cast
    ring
  rw [id]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul ht hm (norm_nonneg _) (by positivity)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hp (sub_nonneg.mpr hp'))]
  have h : p * (1 - p) * ‖circle x - circle y‖ ≤ min 2 d / 4 := by
    exact (mul_le_mul hq hc (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  exact mul_le_mul h hd (norm_nonneg _) (div_nonneg ((norm_nonneg _).trans hc) (by norm_num))

end
end CollatzLocal.Narrow.Delayed
end
