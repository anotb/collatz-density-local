module

public import Level.Count.Delay.DelayedShortDefs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A uniform error for a row of complex partial sums

The interpolation error and the two endpoint rounding errors are
charged independently, in the integer units of the row.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Short
open CollatzPosDens ArcInteger Five Five.Marked Five.Residual
open scoped Real
noncomputable section

theorem D_pos : (0 : ℝ) < D := r48_pos

theorem norm_val (z : Column.Pair ℤ) :
    ‖val z‖ ≤ (Column.length z : ℝ) / D :=
  (Column.length_valid z).norm D

theorem lo_le (b : State) : ‖val b.lo‖ ≤ (radius b : ℝ) / D :=
  (norm_val _).trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (le_max_left _ _)) D_pos.le)

theorem hi_le (b : State) : ‖val b.hi‖ ≤ (radius b : ℝ) / D :=
  (norm_val _).trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (le_max_right _ _)) D_pos.le)

theorem gap_le (b : State) : ‖val b.hi - val b.lo‖ ≤ (gap b : ℝ) / D := by
  have he : val b.hi - val b.lo =
      val ⟨b.hi.x - b.lo.x, b.hi.y - b.lo.y⟩ := by
    simp only [val, value, Column.asPoint, Baby.coord, Int.cast_sub]
    ring
  rw [he]
  exact norm_val _

theorem divide_up (x y : ℕ) (hy : 0 < y) :
    (x : ℝ) / y ≤ ((x/y : ℕ) : ℝ) + 1 := by
  rw [div_le_iff₀ (by exact_mod_cast hy : (0 : ℝ) < y)]
  exact_mod_cast (show x ≤ (x/y+1)*y by
    rw [add_mul, one_mul, mul_comm (x/y)]
    have h₁ := Nat.div_add_mod x y
    have h₂ := Nat.mod_lt x hy
    omega)

theorem chord_bound (x y m r : ℕ) (hy : 0 < y) :
    chordError ((x : ℝ)/y) ((m : ℝ)/D) ((r : ℝ)/D) ≤
      (chord x y m r : ℝ) / D := by
  have hd := D_pos
  have hyp : (0 : ℝ) < y := by exact_mod_cast hy
  rw [chordError, chord, Nat.cast_min, ← min_div_div_right hd.le]
  refine min_le_min (by push_cast; exact (mul_div_assoc _ _ _).symm.le) ?_
  have h := divide_up (x*x*m + 2*min (2*y) x*y*r) (8*y*y) (by positivity)
  rw [Nat.cast_add, Nat.cast_one]
  refine le_trans ?_ (div_le_div_of_nonneg_right h hd.le)
  push_cast
  rw [show min (2 * (y:ℝ)) x = min 2 ((x:ℝ)/y) * y by
    rw [← div_left_inj' hyp.ne', ← min_div_div_right hyp.le, mul_div_cancel_right₀ _ hyp.ne',
      mul_div_cancel_right₀ _ hyp.ne']]
  apply le_of_eq
  field_simp
  ring

def rad (i l t k : ℕ) : ℝ := 2 * π * (i*3^k : ℕ) / (2^(l+t+1) : ℕ)

theorem rad_width (i l t k : ℕ) :
    |rad (i+1) l t k - rad i l t k| ≤
      ((44*3^k : ℕ) : ℝ) / (7*2^(l+t+1) : ℕ) := by
  unfold rad
  push_cast
  rw [← sub_div, ← mul_sub, ← sub_mul, add_sub_cancel_left, one_mul,
    abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π * 3^k),
    abs_of_pos (by positivity : (0 : ℝ) < 2^(l+t+1)), ← div_div]
  have hπ : 2 * π ≤ (44:ℝ) / 7 := by linarith only [Real.pi_lt_d6]
  rw [show 44 * (3:ℝ)^k / 7 = 44 / 7 * 3^k by ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hπ (by positivity))
    (by positivity)

theorem rotated (a b : Column.Pair ℤ) (m : ℕ) (hb : ‖val b‖ ≤ (m : ℝ) / D)
    (i l t k : ℕ) :
    ‖val a / 2 + circle (rad i l t k) * val b / 2 -
        val (Column.child a b (phase i l t k))‖ ≤
      (32 * m / (D : ℝ) + 4) / (2*D) := by
  have hd := D_pos
  have hz : ‖circle (rad i l t k) - val (phase i l t k)‖ ≤ 32 / (D : ℝ) :=
    (phasePoint_ok _ _).bound (by positivity)
  have hr := (Column.child_near a b (phase i l t k) 0 0 0 0).bound
    (M := D) (by decide) (by decide)
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (val a / 2 + val b * val (phase i l t k) / 2) _).trans
  rw [add_sub_add_left_eq_sub, ← sub_div, mul_comm (val b), ← sub_mul,
    norm_div, norm_mul, Complex.norm_ofNat, mul_comm (val (phase i l t k)) (val b)]
  refine (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul hz hb (norm_nonneg _) (by positivity)) (by norm_num : (0:ℝ) ≤ 2)) hr).trans_eq ?_
  change 32 / (D:ℝ) * ((m:ℝ) / D) / 2 + ((4*D : ℕ) : ℝ) / (2*D*D) = _
  push_cast
  field_simp

private theorem debt_bound (l t k : ℕ) (a b : State) :
    (width a + width b) / 2 +
      (chord (44*3^k) (7*2^(l+t+1)) (radius b) (gap b) : ℝ) / D / 2 +
      (32 * radius b / (D:ℝ) + 4) / (2*D) ≤ (debt l t k a b : ℝ) / D := by
  have hd := D_pos
  let c := chord (44*3^k) (7*2^(l+t+1)) (radius b) (gap b)
  have hx := divide_up (32 * radius b) D (by decide)
  rw [Nat.cast_mul, Nat.cast_ofNat] at hx
  have he : a.err + b.err + c + 32 * radius b / D + 5 ≤ 2 * debt l t k a b := by
    unfold debt
    change a.err + b.err + c + 32 * radius b / D + 5 ≤
      2*((a.err + b.err + c + 32 * radius b / D + 6)/2)
    omega
  have he' : (a.err:ℝ) + b.err + c + ((32 * radius b / D : ℕ) : ℝ) + 5 ≤
      2 * (debt l t k a b : ℝ) := by exact_mod_cast he
  calc
    _ = ((a.err:ℝ) + b.err + c + 32 * radius b / (D:ℝ) + 4) / (2*D) := by
      unfold c width
      ring
    _ ≤ 2 * (debt l t k a b : ℝ) / (2*D) :=
      div_le_div_of_nonneg_right (by linarith only [hx,he']) (by positivity)
    _ = _ := by field_simp

theorem step_bound {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (i l t j : ℕ)
    (a b : State) {x y : ℂ} (ha : ‖x - interp p a‖ ≤ width a)
    (hb : ‖y - interp p b‖ ≤ width b) :
    ‖x / 2 + circle (mixR p (rad i l t (j-1)) (rad (i+1) l t (j-1))) * y / 2 -
      interp p (step i l t j a b)‖ ≤ width (step i l t j a b) := by
  let k := j - 1
  let v := rad i l t k
  let w := rad (i+1) l t k
  let z := circle (mixR p v w)
  have hz : ‖z‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  let F := interp p a / 2 + z * interp p b / 2
  let G := interp p a / 2 + blend p (circle v * val b.lo) (circle w * val b.hi) / 2
  have hh : ‖x / 2 + z * y / 2 - F‖ ≤ (width a + width b) / 2 := by
    unfold F
    rw [add_sub_add_comm, ← sub_div, ← sub_div, ← mul_sub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_div, norm_mul, hz, one_mul, Complex.norm_ofNat, ← add_div]
    exact div_le_div_of_nonneg_right (add_le_add ha hb) (by norm_num)
  have hc : ‖F - G‖ ≤
      (chord (44*3^k) (7*2^(l+t+1)) (radius b) (gap b) : ℝ) / D / 2 := by
    unfold F G
    rw [add_sub_add_left_eq_sub, ← sub_div, norm_div, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right
      ((product_chord hp hp' (rad_width i l t k) (lo_le b) (hi_le b) (gap_le b)).trans
        (chord_bound _ _ _ _ (by positivity))) (by norm_num)
  have he : ‖G - interp p (step i l t j a b)‖ ≤
      (32 * radius b / (D:ℝ) + 4) / (2*D) := by
    have hl := rotated a.lo b.lo _ (lo_le b) i l t k
    have hr := rotated a.hi b.hi _ (hi_le b) (i+1) l t k
    refine le_trans ?_ (blend_le hp hp' hl hr)
    apply le_of_eq
    congr 1
    simp only [G, interp, step, blend, v, w, k]
    ring
  refine (norm_sub_le_norm_sub_add_norm_sub _ F _).trans ?_
  refine (add_le_add hh ((norm_sub_le_norm_sub_add_norm_sub F G _).trans
    (add_le_add hc he))).trans ?_
  rw [← add_assoc]
  exact debt_bound l t k a b

end
end CollatzLocal.Narrow.Delayed.Short
end
