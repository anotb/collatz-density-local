module
public import D37Layout
public import D37StageBase

/-! The height of an assembled word, proved with exact rational weights. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port

open Finset _root_.CollatzLocal.Five CollatzPosDens.Level.FixedTime

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

variable {u v : BWord} {x t : ℕ}

theorem extend_word (hx : 0 < x) (hu : BValid (x:ℚ) u)
    (hv : BValid (clockSrc x u : ℚ) v) :
    BValid (x:ℚ) (u ++ v) ∧ clockSrc x (u ++ v) = clockSrc (clockSrc x u) v := by
  have he := bsrc_append u v (x:ℚ)
  rw [clockSrc_eq hx hu] at he
  constructor
  · unfold BValid
    rwa [he]
  · change (bsrc (u ++ v) x).num.toNat = _
    rw [he]
    rfl

private theorem scale_eq (hv : LayoutShape v) (d : ℕ) :
    (3:ℚ)^19879 * (2^(17757+d) * bwt (u ++ v)) =
      2^d * (3^20410 * bwt u) := by
  rw [bwt_append, show bwt v = (3:ℚ)^531 / 2^17757 by rw [bwt,hv.1,hv.2.1],
      pow_add, show 20410 = 19879+531 by rfl, pow_add]
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc,
      div_eq_iff (by positivity)]
  ac_rfl

theorem scale_lower (hv : LayoutShape v)
    (hl : 1 ≤ (2:ℚ)^292 * 3^20410 * bwt u) :
    1 ≤ (2:ℚ)^49558 * bwt (u ++ v) := by
  have h : (3:ℚ)^19879 ≤ 2^31509 := by
    exact_mod_cast (by decide +kernel : (3:ℕ)^19879 ≤ 2^31509)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < 3^19879)
  rw [mul_one, show 49558 = 17757+(31509+292) by rfl,
    scale_eq hv, pow_add, mul_assoc, ← mul_assoc (2^292 : ℚ)]
  exact h.trans (le_mul_of_one_le_right (by positivity) hl)

theorem scale_upper (hv : LayoutShape v)
    (hu : (3:ℚ)^20410 * bwt u ≤ 2^55) :
    (2:ℚ)^49209 * bwt (u ++ v) ≤ 1 := by
  have h : (2:ℚ)^31507 ≤ 3^19879 := by
    exact_mod_cast (by decide +kernel : (2:ℕ)^31507 ≤ 3^19879)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < 3^19879)
  rw [mul_one, show 49209 = 17757+31452 by rfl, scale_eq hv]
  apply le_trans (mul_le_mul_of_nonneg_left hu (by positivity : (0:ℚ) ≤ 2^31452))
  rw [← pow_add]
  exact h

private theorem low_offset (hc : ones u ≤ 7412) :
    boff u + (2:ℚ)^14232 ≤ 2^14233 := by
  have hh := (offset_by_marks u).trans
    (sub_le_self _ (by norm_num : (0:ℚ) ≤ 1))
  have h := hh.trans (pow_le_pow_right₀ (by norm_num)
    (hc.trans (by decide : 7412 ≤ 14232)))
  exact (add_le_add_left h _).trans_eq (by
    rw [← mul_two, ← pow_succ])

theorem band_of_scale (hv : BValid (x:ℚ) u)
    (hx : 2^14233 ≤ x) (hx' : x < 2^14233 * 2^41)
    (hc : ones u ≤ 7412)
    (hl : 1 ≤ (2:ℚ)^49558 * bwt u)
    (hu : (2:ℚ)^49209 * bwt u ≤ 1) :
    2^63441 ≤ clockSrc x u ∧ clockSrc x u < 2^63832 := by
  have hx0 : 0 < x := (Nat.two_pow_pos _).trans_le hx
  have h := affine_identity u (x:ℚ)
  rw [clockSrc_eq hx0 hv] at h
  have h' : (2:ℚ)^14232 ≤ bwt u * clockSrc x u := by
    suffices hz : (2:ℚ)^14232 + boff u ≤ bwt u * clockSrc x u + boff u from
      le_of_add_le_add_right hz
    rw [← h]
    exact (add_comm _ _).le.trans ((low_offset hc).trans (by exact_mod_cast hx))
  constructor
  · have ht : (2:ℚ)^63441 ≤ clockSrc x u := by
      apply le_of_mul_le_mul_left _ (bwt_pos u)
      rw [show 63441 = 14232+49209 by rfl, pow_add, mul_left_comm, mul_comm (bwt u)]
      exact (mul_le_of_le_one_right (by positivity) hu).trans h'
    exact_mod_cast ht
  · have ht : (clockSrc x u : ℚ) < 2^63832 := by
      apply lt_of_mul_lt_mul_left _ (bwt_pos u).le
      have hle : bwt u * clockSrc x u ≤ (x:ℚ) :=
        (le_add_of_nonneg_right (boff_nonneg u)).trans h.ge
      have hx'' : (x:ℚ) < 2^14274 := by
        rw [show 14274 = 14233+41 by rfl, pow_add]
        exact_mod_cast hx'
      refine (hle.trans_lt hx'').trans_le ?_
      rw [show 63832 = 14274+49558 by rfl, pow_add, mul_left_comm, mul_comm (bwt u)]
      exact le_mul_of_one_le_right (by positivity) hl
    exact_mod_cast ht

#print axioms extend_word
#print axioms scale_lower
#print axioms scale_upper
#print axioms band_of_scale

end CollatzLocal.Narrow.DensityRoute.Port
end
