module
public import RouteWord
import Mathlib.Tactic.Positivity

/-!
# Receiver heights for a power supply and any suffix of 531 marks

The two integer price inequalities control opposite sides of the band.
The affine correction is paid with a single extra bit from the input.
-/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.JetEnd
open Finset _root_.CollatzLocal.Five CollatzPosDens.Level.FixedTime Port

set_option maxHeartbeats 2300000
set_option maxRecDepth 16000
set_option exponentiation.threshold 700000

variable {u v w : BWord} {x B a b k M U L c : ℕ}


def Fit (c : ℕ) (v : BWord) := v.length = c ∧ ones v = 531

theorem Fit.price {p : ℕ} (h : Fit c v) (hp : (2:ℕ)^c ≤ 2^p * 3^531) :
    1 ≤ (2:ℚ)^p * bwt v := by
  rw [bwt, h.1, h.2, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
  exact_mod_cast hp

def TerminalWord (c : ℕ) (good : ℕ → Prop) (y : ℕ) (v : BWord) : Prop :=
  Fit c v ∧ BValid (y:ℚ) v ∧
  clockSrc y v % 3^37 = 231286882018804460 ∧ good (clockSrc y v % 3^1560)

def Suffixes (c : ℕ) (E : Finset ℕ) (good : ℕ → Prop) : Prop :=
  ∀ y, Stage.Target E y → ∃ v, TerminalWord c good y v

private theorem scale (M : ℕ) (u : BWord) (hv : Fit c v) :
    (2:ℚ)^c * 3^M * bwt (u++v) = 3^M * bwt u * 3^531 := by
  have he : bwt v = (3:ℚ)^531 / 2^c := by rw [bwt,hv.1,hv.2]
  rw [bwt_append,he,← mul_div_assoc,← mul_div_assoc,
      div_eq_iff (by positivity : (2:ℚ)^c ≠ 0)]
  ac_rfl

private theorem lower_weight (hv : Fit c v) (hu : 3^M * bwt u ≤ 2^L)
    (hl : (2:ℕ)^(a+L)*3^531 ≤ 2^(B-3+c)*3^M) :
    (2:ℚ)^a * bwt (u++v) ≤ 2^(B-3) := by
  have hl' : (2:ℚ)^(a+L)*3^531 ≤ 2^(B-3+c)*3^M := by exact_mod_cast hl
  rw [pow_add 2 a,pow_add 2 (B-3)] at hl'
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < 2^c * 3^M)
  calc
    _ = 2^a * (2^c * 3^M * bwt (u++v)) := by ac_rfl
    _ = 2^a * (3^M * bwt u * 3^531) := by rw [scale M u hv]
    _ ≤ 2^a * 2^L * 3^531 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity)) (by positivity)
    _ ≤ _ := hl'.trans_eq (by rw [mul_assoc,mul_comm])

private theorem rotate (w x y z : ℚ) : w*x*y*z = z*w*y*x := by ac_rfl

private theorem upper_weight (hv : Fit c v) (hu : 1 ≤ 2^U * 3^M * bwt u)
    (hh : (2:ℕ)^(B+2+c+U)*3^M ≤ 2^b*3^531) :
    (2:ℚ)^(B+2) ≤ 2^b * bwt (u++v) := by
  have hh' : (2:ℚ)^(B+2+c+U)*3^M ≤ 2^b*3^531 := by exact_mod_cast hh
  rw [pow_add 2 (B+2+c),pow_add 2 (B+2)] at hh'
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < 2^c * 3^M * 2^U)
  calc
    _ = 2^(B+2) * 2^c * 2^U * 3^M := rotate _ _ _ _
    _ ≤ 2^b * 3^531 := hh'
    _ ≤ 2^b * 3^531 * (2^U * 3^M * bwt u) := le_mul_of_one_le_right (by positivity) hu
    _ = 2^b * (2^c * 3^M * bwt (u++v)) * 2^U := by rw [scale M u hv]; ac_rfl
    _ = _ := by ac_rfl

private theorem offset (hB : 5 ≤ B) (hc : ones w ≤ B-3) :
    boff w + (2:ℚ)^(B-3) ≤ 2^(B-2) := by
  have hh := (offset_by_marks w).trans (sub_le_self _ (by norm_num : (0:ℚ) ≤ 1))
  have h := hh.trans (pow_le_pow_right₀ (by norm_num) hc)
  exact (add_le_add_left h _).trans_eq (by
    rw [← mul_two,← pow_succ,show B-3+1=B-2 by omega])

theorem receiver_band (hB : 5 ≤ B) (hx : 2^(B-2) ≤ x) (hy : x < 2^(B+2))
    (hw : BValid (x:ℚ) (u++v)) (hv : Fit c v)
    (hc : ones u ≤ k) (hk : k+531 ≤ B-3)
    (hu : 1 ≤ 2^U * 3^M * bwt u) (hu' : 3^M * bwt u ≤ 2^L)
    (hl : (2:ℕ)^(a+L)*3^531 ≤ 2^(B-3+c)*3^M)
    (hh : (2:ℕ)^(B+2+c+U)*3^M ≤ 2^b*3^531) :
    2^a ≤ clockSrc x (u++v) ∧ clockSrc x (u++v) < 2^b := by
  have hcap : ones (u++v) ≤ B-3 := by
    rw [ones_append,hv.2]
    omega
  have h := affine_identity (u++v) (x:ℚ)
  rw [clockSrc_eq ((Nat.two_pow_pos _).trans_le hx) hw] at h
  constructor
  · have floor : (2:ℚ)^(B-3) ≤ bwt (u++v) * clockSrc x (u++v) := by
      suffices hz : (2:ℚ)^(B-3) + boff (u++v) ≤
          bwt (u++v) * clockSrc x (u++v) + boff (u++v) from le_of_add_le_add_right hz
      rw [← h]
      exact (add_comm _ _).le.trans ((offset hB hcap).trans (by exact_mod_cast hx))
    have hd : (2:ℚ)^a ≤ clockSrc x (u++v) := by
      apply le_of_mul_le_mul_left _ (bwt_pos (u++v))
      rw [mul_comm (bwt (u++v)) (2^a)]
      exact (lower_weight hv hu' hl).trans floor
    exact_mod_cast hd
  · have hd : (clockSrc x (u++v):ℚ) < 2^b := by
      apply lt_of_mul_lt_mul_left _ (bwt_pos (u++v)).le
      have hle : bwt (u++v) * clockSrc x (u++v) ≤ (x:ℚ) :=
        (le_add_of_nonneg_right (boff_nonneg _)).trans h.ge
      rw [mul_comm (bwt (u++v)) (2^b)]
      exact (hle.trans_lt (by exact_mod_cast hy : (x:ℚ) < 2^(B+2))).trans_le
        (upper_weight hv hu hh)
    exact_mod_cast hd

#print axioms receiver_band
end CollatzLocal.Narrow.DensityRoute.JetEnd
end
