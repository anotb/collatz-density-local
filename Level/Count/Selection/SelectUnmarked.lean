module

public import Level.Count.Selection.SelectWeights

/-!
# Real estimates from the primitive profile tables

Compare the exact squared weight with both rational bounds, then
use the positive lower endpoint in the denominator of the transform.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open CollatzPosDens

private theorem cast_square {L U X Y : ℕ} {x : ℝ} (hx : 0 < x) (hy : 0 < Y)
    (he : x ^ 2 = (X : ℝ) / Y)
    (hl : L^2 * Y ≤ X * (2^96)^2) (hu : X * (2^96)^2 ≤ U^2 * Y) :
    (L : ℝ)/2^96 ≤ x ∧ x ≤ (U : ℝ)/2^96 := by
  constructor
  · apply le_of_sq_le_sq _ hx.le
    rw [div_pow, he, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hl
  · apply le_of_sq_le_sq _ (by positivity)
    rw [he, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hu

variable {s : ℕ}

theorem selectWeightBounds (hs : s ≤ 800) :
    (selectLow s : ℝ) / 2^96 ≤ unmarkedWeight s ∧
      unmarkedWeight s ≤ (selectHigh s : ℝ) / 2^96 := by
  have h := selectWeightCheck s hs
  have hd : 0 < selectWeightDen s := by
    unfold selectWeightDen
    exact Nat.mul_pos (Nat.pow_pos (unmarkedDen_pos _)) (by positivity)
  exact cast_square (X := selectWeightNum s) (unmarkedWeight_pos s) hd
    (unmarkedWeight_sq s) h.1 h.2.1

theorem selectLow_le (hs : s ≤ 800) :
    (selectLow s : ℝ) / 2^96 ≤ unmarkedWeight s := (selectWeightBounds hs).1

theorem selectHigh_ge (hs : s ≤ 800) :
    unmarkedWeight s ≤ (selectHigh s : ℝ) / 2^96 := (selectWeightBounds hs).2

private theorem inv_cast {x : ℝ} {N U : ℕ} (hx : 0 < x)
    (hl : (N : ℝ)/2^96 ≤ x) (h : (2^96)^2 ≤ U*N) : 1 / x ≤ (U : ℝ)/2^96 := by
  have he : ((2 : ℝ)^96)^2 ≤ (U : ℝ)*N := by exact_mod_cast h
  rw [div_le_div_iff₀ hx (by positivity), one_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg U))
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), ← sq]
  exact he

theorem selectU_ge (hs : s ≤ 800) :
    1 / unmarkedWeight s ≤ (selectU s : ℝ) / 2^96 :=
  inv_cast (unmarkedWeight_pos s) (selectLow_le hs) (selectWeightCheck s hs).2.2.1

theorem selectU_bound (hp : PrimitiveProfile) (hs : s ≤ 800)
    (x : ResidueGroup s) (hx : IsUnit x) :
    ‖refLawDft s x‖ ≤ (selectU s : ℝ) / 2^96 :=
  (hp s x hx).trans (selectU_ge hs)

private theorem selectLocal_eq (d : ℕ) :
    localWeight d = (selectLocalNum d : ℝ) / selectLocalDen d := by
  rw [localWeight, selectLocalNum, selectLocalDen, show (1.075 : ℝ) = 1075 / 1000 by norm_num,
    show (1.030 : ℝ) = 1030 / 1000 by norm_num, div_pow, div_pow, div_mul_div_comm,
    div_mul_div_comm]
  push_cast <;> rfl

private theorem steep_cast {N D G Z : ℕ} (hn : 0 < N) (hd : 0 < D)
    (h : 5650 * 2^96 * D ≤ Z * N * (1000 + G)) :
    5.65 / ((N : ℝ) / D) / (1 + G / (1000 : ℝ)) ≤ (Z : ℝ) / 2^96 := by
  have h' : (5650 : ℝ) * 2^96 * D ≤ (Z : ℝ) * N * (1000 + G) := by exact_mod_cast h
  field_simp
  linarith only [h']

theorem selectSteep_ge (hs : s ≤ 800) :
    steepBound s ≤ (selectSteep s : ℝ) / 2^96 := by
  rw [steepBound, shortBound, selectLocal_eq]
  refine steep_cast ?_ ?_ (selectWeightCheck s hs).2.2.2.2.2
  · have ha : 0 < localSeed (min 180 (s+4)) := by unfold localSeed; split <;> decide
    unfold selectLocalNum
    positivity
  · unfold selectLocalDen
    positivity

theorem selectLow_pos (hs : s ≤ 800) : 0 < selectLow s :=
  (selectWeightCheck s hs).2.2.2.1

theorem selectU_pos (hs : s ≤ 800) : 0 < (selectU s : ℝ) / 2^96 :=
  lt_of_lt_of_le (one_div_pos.mpr (unmarkedWeight_pos s)) (selectU_ge hs)

theorem selectU_anti {t : ℕ} (hst : s ≤ t) (ht : t ≤ 800) : selectU t ≤ selectU s := by
  induction hst with
  | refl => exact le_rfl
  | @step u _ ih =>
    have hh := (selectWeightCheck u (by omega)).2.2.2.2.1 ht
    exact hh.trans (ih (by omega))

end CollatzLocal.Narrow
end
