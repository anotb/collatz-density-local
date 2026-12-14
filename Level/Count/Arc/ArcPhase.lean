module

public import Level.Count.Arc.ArcTransfer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A real interval and seventeen binary digits suffice for a row test

For a centered numerator `2^u a`, choose the odd residue `b = -a / 3^s`
modulo `2^17`. The phase at position `t+1` is the sum of a real turn
depending on the centered frequency and a dyadic turn depending on `b`.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open CollatzPosDens Five.Residual
open scoped Real
noncomputable section

variable {a : ℤ} {s u b t j : ℕ}

theorem odd_lift (s : ℕ) (ha : Odd a) :
    ∃ b : ℕ, b < 2 ^ 17 ∧ Odd b ∧ (2 : ℤ) ^ 17 ∣ a + b * 3 ^ s := by
  let r := -(a : ZMod (2 ^ 17)) * (43691 : ZMod (2 ^ 17)) ^ s
  have hi : (43691 : ZMod (2 ^ 17)) * 3 = 1 := by
    have h := congrArg (fun m : ℕ => (m : ZMod (2^17)))
      (show 43691*3 = 2^17+1 by decide)
    rw [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one] at h
    norm_num at h
    exact h
  have hd : (2 : ℤ) ^ 17 ∣ a + (r.val : ℤ) * 3 ^ s := by
    rw [← show ((2^17 : ℕ) : ℤ) = 2^17 by norm_num, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    change (a : ZMod (2^17)) + -(a : ZMod (2^17)) * 43691^s * 3^s = 0
    rw [mul_assoc, ← mul_pow, hi, one_pow, mul_one, add_neg_cancel]
  refine ⟨r.val, r.val_lt, ?_, hd⟩
  rcases Nat.even_or_odd r.val with he | ho
  · have he' : Even (r.val : ℤ) := by exact_mod_cast he
    obtain ⟨v, hv⟩ := he'.mul_right ((3 : ℤ)^s)
    obtain ⟨m, hm⟩ := hd
    obtain ⟨k, hk⟩ := ha
    rw [hk, hv] at hm
    norm_num at hm
    exfalso
    omega
  exact ho

def angle (θ : ℝ) (u b t j : ℕ) : ℝ :=
  2 * π * (θ + b * (2 : ℝ)^u) * 3^j / 2^(t+1)

def circle (θ : ℝ) : ℂ := Complex.exp (Complex.I * θ)

theorem phase_eq (hb : (2 : ℤ) ^ 17 ∣ a + b * 3 ^ s) (ht : t < u + 17) (j : ℕ) :
    turn (-(2 ^ u * (a : ResidueGroup s))) t j =
      circle (angle ((2 : ℝ) ^ u * a / 3 ^ s) u b t j) := by
  obtain ⟨k, hk⟩ := hb
  let m := (2 : ℤ) ^ (u+17-(t+1)) * k
  have hm : (2 : ℤ) ^ (t+1) * m = 2^u * (a + b*3^s) := by
    rw [hk, show m = (2 : ℤ) ^ (u+17-(t+1)) * k by rfl,
      ← mul_assoc, ← pow_add, Nat.add_sub_of_le ht, pow_add, mul_assoc]
  have he : (m : ResidueGroup s) = 2 ^ u * a * (2⁻¹) ^ (t+1) := by
    have hh := congrArg (fun q : ℤ => (q : ResidueGroup s)) hm
    push_cast at hh
    rw [three_pow_self_residueGroup, mul_zero, add_zero] at hh
    apply ((isUnit_two_residueGroup s).pow (t+1)).mul_left_cancel
    rw [hh, mul_left_comm (2 ^ (t+1)), two_pow_mul_inv_two_pow, mul_one]
  have hc : (2 : ℂ) ^ (t+1) * m = 2^u * (a + b*3^s) := by exact_mod_cast hm
  rw [turn, neg_mul, mul_neg, neg_neg, ← he,
    ← show ((3^j * m : ℤ) : ResidueGroup s) = 3^j * m by push_cast; rfl,
    fxChar_intCast, circle, angle]
  congr 1
  push_cast
  have hm' : (m : ℂ) = 2^u * (a + b*3^s) / (2 : ℂ)^(t+1) := by
    rw [eq_div_iff (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0)), mul_comm]
    exact hc
  rw [hm']
  field_simp
  <;> ring

theorem circle_sub_le (x y : ℝ) : ‖circle x - circle y‖ ≤ |x-y| := by
  have he : circle x - circle y =
      circle y * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    unfold circle
    rw [mul_sub, mul_one, ← Complex.exp_add, Complex.ofReal_sub, ← mul_add,
      show (y : ℂ) + (x - (y : ℂ)) = x by ring]
  rw [he, norm_mul, circle, Complex.norm_exp_I_mul_ofReal, one_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem interval_phase {θ c r : ℝ} (h : |θ - c| ≤ r) (u b t j : ℕ) :
    ‖circle (angle θ u b t j) - circle (angle c u b t j)‖ ≤
      min 2 (44 / 7 * r * 3 ^ j / 2 ^ (t+1)) := by
  refine le_min ((norm_sub_le _ _).trans ?_) ((circle_sub_le _ _).trans ?_)
  · simp only [circle, Complex.norm_exp_I_mul_ofReal]
    norm_num
  rw [angle, angle, ← sub_div, ← sub_mul, ← mul_sub, add_sub_add_right_eq_sub,
    abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * π),
    abs_of_pos (by positivity : (0 : ℝ) < 3^j),
    abs_of_pos (by positivity : (0 : ℝ) < 2^(t+1))]
  have hp : 2 * π ≤ 44 / 7 := by linarith only [Real.pi_lt_d6]
  have hr := (abs_nonneg _).trans h
  gcongr

end
end CollatzLocal.Narrow
end
