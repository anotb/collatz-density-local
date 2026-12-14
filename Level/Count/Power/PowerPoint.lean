module

public import Level.Five.BabyNorm
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Fixed-point arithmetic for the localized dyadic estimate

Both coordinates use one common denominator. A complex product or an
averaging operation truncates its two coordinates, with an error less
than two units of the last place.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Orbit
open Five.Baby (coord)

def scale : ℕ := 100000000000000000000

structure Pair where
  x : ℤ
  y : ℤ
  deriving DecidableEq

namespace Pair

def zero : Pair := ⟨0,0⟩
def one : Pair := ⟨scale,0⟩

def plus (p q : Pair) : Pair := ⟨p.x + q.x, p.y + q.y⟩
def minus (p q : Pair) : Pair := ⟨p.x - q.x, p.y - q.y⟩

def times (p q : Pair) : Pair :=
  ⟨(p.x * q.x - p.y * q.y) / scale, (p.x * q.y + p.y * q.x) / scale⟩

def mid (p q : Pair) : Pair := ⟨(p.x + q.x) / 2, (p.y + q.y) / 2⟩

def iterate (z : Pair) : ℕ → Pair
  | 0 => one
  | n+1 => z.times (iterate z n)

def sq (p : Pair) : ℕ := p.x.natAbs ^ 2 + p.y.natAbs ^ 2

noncomputable section
def val (p : Pair) : ℂ := coord p.x p.y / scale

theorem scale_pos : 0 < (scale : ℝ) := by norm_num [scale]
theorem scale_ne : (scale : ℂ) ≠ 0 := by norm_num [scale]

theorem zero_val : zero.val = 0 := by simp [val, zero, coord]
theorem one_val : one.val = 1 := by norm_num [val, one, coord, scale]

theorem plus_val (p q : Pair) : (p.plus q).val = p.val + q.val := by
  simp only [val,plus,coord,Int.cast_add]
  ring

theorem minus_val (p q : Pair) : (p.minus q).val = p.val - q.val := by
  simp only [val,minus,coord,Int.cast_sub]
  ring

private theorem floor (x y : ℤ) {d : ℕ} (hd : 0 < d) :
    ‖coord x y / (d : ℂ) - coord (x / d) (y / d)‖ ≤ 2 := by
  have hn : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hp : (0 : ℤ) < d := by exact_mod_cast hd
  have h (a : ℤ) : (a : ℂ) - (↑(a / (d : ℤ)) : ℂ) * d = ((a % (d : ℤ) : ℤ) : ℂ) := by
    have he : a - a / d * d = a % d := by
      exact sub_eq_of_eq_add (Int.emod_add_ediv_mul a d).symm
    exact_mod_cast he
  have hx := h x
  have hy := h y
  rw [show coord x y / (d : ℂ) - coord (x / d) (y / d) =
        (coord x y - coord (x / d) (y / d) * d) / d by field_simp, norm_div, Complex.norm_natCast,
    div_le_iff₀ (Nat.cast_pos.mpr hd)]
  have he : coord x y - coord (x / d) (y / d) * d = coord (x % d) (y % d) := by
    rw [coord, coord, coord, ← hx, ← hy]
    ring
  rw [he]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have hb (a : ℤ) : |((a % (d : ℤ) : ℤ) : ℝ)| ≤ d := by
    rw [abs_of_nonneg (by exact_mod_cast Int.emod_nonneg a hp.ne')]
    exact_mod_cast (Int.emod_lt_of_pos a hp).le
  simp only [coord, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero, zero_add]
  linarith only [hb x, hb y]

theorem times_error (p q : Pair) :
    ‖p.val * q.val - (p.times q).val‖ ≤ 2 / (scale : ℝ) := by
  let x := p.x * q.x - p.y * q.y
  let y := p.x * q.y + p.y * q.x
  have he : coord p.x p.y * coord q.x q.y = coord x y := by
    unfold coord x y
    push_cast
    linear_combination (p.y : ℂ) * q.y * Complex.I_sq
  rw [val, val, val, div_mul_div_comm, he, ← div_div, ← sub_div, norm_div,
    Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (floor x y (by decide : 0 < scale)) scale_pos.le

theorem mid_error (p q : Pair) :
    ‖(p.val + q.val) / 2 - (p.mid q).val‖ ≤ 2 / (scale : ℝ) := by
  rw [← plus_val, val, val, div_right_comm, ← sub_div, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ scale_pos.le
  simpa only [Nat.cast_ofNat, plus, mid] using
    floor (p.x + q.x) (p.y + q.y) (by decide : 0 < 2)

theorem norm_sq (p : Pair) : ‖p.val‖ ^ 2 = (p.sq : ℝ) / (scale : ℝ) ^ 2 := by
  have he : coord p.x p.y = ((p.x : ℝ) : ℂ) + ((p.y : ℝ) : ℂ) * Complex.I := by
    simp [coord]
  rw [val, norm_div, Complex.norm_natCast, div_pow, he, Complex.norm_add_mul_I,
    Real.sq_sqrt (by positivity), sq]
  simp

end
end Pair

open Finset

def zeta : Pair := ⟨99999999540410731289, 9587379909597734⟩
def turn256 : Pair := ⟨99969881869620421862, 2454122852291228531⟩

def phaseAt (q : ℕ) : Pair :=
  (Pair.iterate zeta (q % 256)).times (Pair.iterate turn256 (q / 256))

noncomputable section

def chi (n : ℕ) : ℂ := ZMod.stdAddChar (n : ZMod (2 ^ 16))

theorem chi_unit (n : ℕ) : ‖chi n‖ = 1 := AddChar.norm_apply _ _

private def smallAngle : ℝ := 2 * 3.14159265358979323846 / 65536

private def taylor : ℂ :=
  ∑ j ∈ range 5, (Complex.I * smallAngle) ^ j / j.factorial

private theorem angle_error :
    ‖chi 1 - Complex.exp (Complex.I * smallAngle)‖ ≤ 1 / (scale : ℝ) := by
  have he : chi 1 = Complex.exp (Complex.I * smallAngle) *
      Complex.exp (Complex.I * ((2 * Real.pi / 65536 - smallAngle : ℝ) : ℂ)) := by
    have h₁ := ZMod.stdAddChar_coe (N := 2 ^ 16) 1
    simp only [Int.cast_one, mul_one] at h₁
    rw [chi,Nat.cast_one, h₁, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he, ← mul_sub_one, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_le, smallAngle,scale,Nat.cast_ofNat]
  constructor
  · linarith only [Real.pi_gt_d20]
  · linarith only [Real.pi_lt_d20]

private theorem series_error :
    ‖Complex.exp (Complex.I * smallAngle) - taylor‖ ≤ 1 / (scale : ℝ) := by
  have hn : ‖Complex.I * (smallAngle : ℂ)‖ = smallAngle := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by unfold smallAngle; positivity)]
  refine (Complex.exp_bound (n := 5) (x := Complex.I * smallAngle)
    (by rw [hn]; norm_num [smallAngle]) (by decide)).trans ?_
  rw [hn]
  norm_num [smallAngle, Nat.factorial, scale]

set_option maxHeartbeats 1200000 in
-- Normalize all five Taylor coefficients with the same twenty-digit denominator.
private theorem final_error : ‖taylor - zeta.val‖ ≤ 2 / (scale : ℝ) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [taylor, sum_range_succ, sum_range_zero, mul_pow, ← Complex.ofReal_pow]
  norm_num [smallAngle, Nat.factorial, Complex.mul_re, Complex.mul_im, Complex.I_sq,
    Complex.I_pow_three, Complex.I_pow_four, zeta, Pair.val, scale,coord]

theorem zeta_close : ‖chi 1 - zeta.val‖ ≤ 4 / (scale : ℝ) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp (Complex.I * smallAngle)) _).trans ?_
  refine (add_le_add angle_error ((norm_sub_le_norm_sub_add_norm_sub _ taylor _).trans
    (add_le_add series_error final_error))).trans ?_
  norm_num [scale]

private theorem product {a b : ℂ} {p q : Pair} (hb : ‖b‖ = 1) :
    ‖a * b - (p.times q).val‖ ≤
      ‖a - p.val‖ + ‖p.val‖ * ‖b - q.val‖ + 2 / (scale : ℝ) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (p.val*q.val) _).trans
    (add_le_add ?_ (Pair.times_error _ _))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (p.val*b) _).trans_eq ?_
  rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, hb, mul_one]

theorem iter_error {z : Pair} {d : ℕ} {B : ℝ} (hz : ‖z.val‖ ≤ 1)
    (h : ‖chi d - z.val‖ ≤ B / scale) (n : ℕ) :
    ‖chi (d * n) - (Pair.iterate z n).val‖ ≤ n * (B + 2) / scale := by
  induction n with
  | zero => simp [chi, Pair.iterate, Pair.one_val]
  | succ n ih =>
    have he : chi (d * (n+1)) = chi d * chi (d*n) := by
      unfold chi
      rw [Nat.mul_succ, Nat.add_comm, Nat.cast_add, AddChar.map_add_eq_mul]
    rw [he, Pair.iterate, Nat.cast_succ]
    refine (product (chi_unit _)).trans ?_
    refine (add_le_add (add_le_add h
      ((mul_le_of_le_one_left (norm_nonneg _) hz).trans ih)) le_rfl).trans_eq ?_
    ring

private theorem zeta_unit : ‖zeta.val‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [Pair.norm_sq]
  norm_num [Pair.sq,zeta,scale]

private theorem turn_unit : ‖turn256.val‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [Pair.norm_sq]
  norm_num [Pair.sq,turn256,scale]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
-- The kernel evaluates 256 complex products with integer divisions.
private theorem turn_eq : Pair.iterate zeta 256 = turn256 := by decide +kernel

theorem phaseAt_error {q : ℕ} (hq : q < 65536) :
    ‖chi q - (phaseAt q).val‖ ≤ 400000 / (scale : ℝ) := by
  have h₀ := iter_error zeta_unit zeta_close 256
  rw [one_mul,turn_eq] at h₀
  have h₁ : ‖chi 256 - turn256.val‖ ≤ 1536 / (scale : ℝ) := by
    norm_num at h₀
    exact h₀
  have hlo := iter_error zeta_unit zeta_close (q % 256)
  rw [one_mul] at hlo
  have hhi := iter_error turn_unit h₁ (q / 256)
  have h₂ : ((q % 256 : ℕ) : ℝ) ≤ 255 := by exact_mod_cast (show q%256 ≤ 255 by omega)
  have h₃ : ((q / 256 : ℕ) : ℝ) ≤ 255 := by exact_mod_cast (show q/256 ≤ 255 by omega)
  have he : chi q = chi (q % 256) * chi (256 * (q / 256)) := by
    unfold chi
    rw [← AddChar.map_add_eq_mul, ← Nat.cast_add, Nat.mod_add_div]
  have hl : ‖(Pair.iterate zeta (q % 256)).val‖ ≤ 1.001 := by
    refine (norm_le_norm_sub_add _ (chi (q % 256))).trans ?_
    rw [norm_sub_rev, chi_unit]
    norm_num [scale] at hlo
    linarith only [hlo,h₂]
  rw [he, phaseAt]
  refine (product (chi_unit _)).trans ?_
  refine (add_le_add (add_le_add hlo
    (mul_le_mul hl hhi (norm_nonneg _) (by norm_num))) le_rfl).trans ?_
  norm_num [scale]
  linarith only [h₂,h₃]

end

end CollatzLocal.Narrow.Orbit
end
