module

public import Level.Five.HeadCollision
import Level.Five.ClassWordCode
import Level.Five.ClassWordNum

/-!
# The diagonal contribution at a binary head cut

The first bands end two bits before the usual cut. Keep the diagonal
coefficient exactly, even when it exceeds one. The word-injection argument
follows HeadCollisionPack. Its count estimate also gives the translated
strip bound used for the selection before the first clock.
-/

@[expose] public section

namespace CollatzLocal.Narrow
open Five

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime FourRoute

private theorem numerator_cast (n : ℕ) (w : BWord) :
    (classNum w : ResidueGroup n) = 2 ^ w.length * headResidue n w := by
  have h : boff w * 2 ^ w.length = ((classNum w : ℤ) : ℚ) := by
    rw [Int.cast_natCast, classNum_eq]
  rw [headResidue, dyadicRed_boff n w h, Int.cast_natCast, mul_left_comm,
    two_pow_mul_inv_two_pow, mul_one]

private theorem quotient_inj {n : ℕ} {u v : BWord} (hl : u.length = v.length)
    (hd : ones u = ones v) (hy : headResidue n u = headResidue n v)
    (hq : classNum u / 3 ^ n = classNum v / 3 ^ n) : u = v := by
  have hr : classNum u % 3 ^ n = classNum v % 3 ^ n :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (show
      (classNum u : ResidueGroup n) = classNum v by
        rw [numerator_cast, numerator_cast, hl, hy])
  apply classNum_inj hl hd
  calc
    _ = classNum u % 3 ^ n + 3 ^ n * (classNum u / 3 ^ n) := (Nat.mod_add_div _ _).symm
    _ = classNum v := by rw [hr, hq, Nat.mod_add_div]

private theorem distinct_sum (S : Finset ℕ) : S.card ^ 2 ≤ S.card + 2 * ∑ i ∈ S, i := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S h ih =>
    have ha : a ∉ S := fun ha => (h a ha).false
    have hsub : S ⊆ range a := fun i hi => mem_range.mpr (h i hi)
    have hc : S.card ≤ a := by simpa using card_le_card hsub
    rw [card_insert_of_notMem ha, sum_insert ha, add_sq]
    omega

private theorem fiber_count {H n d : ℕ} {y : ResidueGroup n} {C : Finset BWord}
    (hC : ∀ w ∈ C, w.length = H ∧ ones w = d ∧ headResidue n w = y) :
    C.card ^ 2 * 3 ^ n ≤ C.card * 3 ^ n + 2 * ∑ w ∈ C, classNum w := by
  let q (w : BWord) := classNum w / 3 ^ n
  have hinj : Set.InjOn q C := by
    intro u hu v hv he
    obtain ⟨lu, du, yu⟩ := hC u hu
    obtain ⟨lv, dv, yv⟩ := hC v hv
    exact quotient_inj (lu.trans lv.symm) (du.trans dv.symm) (yu.trans yv.symm) he
  have h := distinct_sum (C.image q)
  rw [card_image_of_injOn hinj, sum_image hinj] at h
  refine (Nat.mul_le_mul_right (3 ^ n) h).trans ?_
  rw [add_mul, mul_assoc 2, sum_mul]
  exact add_le_add le_rfl (Nat.mul_le_mul_left _ (sum_le_sum fun w _ => Nat.div_mul_le_self _ _))

private theorem charge_exact {H n d : ℕ} {y : ResidueGroup n} {C : Finset BWord}
    (hC : ∀ w ∈ C, w.length = H ∧ ones w = d ∧ headResidue n w = y) :
    (C.card : ℝ) ^ 2 * 3 ^ n ≤
      (∑ w ∈ C, ((3 : ℝ) ^ n / 2 ^ H + 2 * (boff w : ℝ))) * 2 ^ H := by
  have hc : (C.card : ℝ) ^ 2 * 3 ^ n ≤ (C.card : ℝ) * 3 ^ n +
      2 * ∑ w ∈ C, (classNum w : ℝ) := by exact_mod_cast fiber_count hC
  have he : ∑ w ∈ C, (classNum w : ℝ) = (∑ w ∈ C, (boff w : ℝ)) * 2 ^ H := by
    rw [sum_mul]
    refine sum_congr rfl fun w hw => ?_
    have h := congrArg (fun x : ℚ => (x : ℝ)) (classNum_eq w)
    push_cast at h
    rwa [(hC w hw).1] at h
  rw [he] at hc
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  exact hc.trans_eq (by field_simp)

/-- Sum the exact residue classes at one fixed count. -/
theorem headEnergy_exact {n H : ℕ} {V : Finset BWord}
    (hV : V ⊆ allWords H) (d : ℕ) :
    residueAvg n (fun y => headDensity n H V d y ^ 2) ≤
      (∑ w ∈ V with ones w = d, ((3 : ℝ) ^ n / 2 ^ H + 2 * (boff w : ℝ))) / 2 ^ H := by
  let W := V.filter (fun w => ones w = d)
  rw [residueAvg_def, mul_sum, ← sum_fiberwise W (headResidue n)
    (fun w => (3 : ℝ) ^ n / 2 ^ H + 2 * (boff w : ℝ)), sum_div]
  refine sum_le_sum fun y _ => ?_
  let C := W.filter (fun w => headResidue n w = y)
  have hC : ∀ w ∈ C, w.length = H ∧ ones w = d ∧ headResidue n w = y := by
    intro w hw
    obtain ⟨hw, hy⟩ := mem_filter.mp hw
    obtain ⟨hw, hd⟩ := mem_filter.mp hw
    exact ⟨mem_allWords.mp (hV hw), hd, hy⟩
  calc
    _ = (C.card : ℝ) ^ 2 * 3 ^ n / (2 ^ H) ^ 2 := by
      change ((3 : ℝ) ^ n)⁻¹ * (3 ^ n / 2 ^ H * C.card) ^ 2 = _
      field_simp
    _ ≤ ((∑ w ∈ C, ((3 : ℝ) ^ n / 2 ^ H + 2 * (boff w : ℝ))) * 2 ^ H) / (2 ^ H) ^ 2 :=
      div_le_div_of_nonneg_right (charge_exact hC) (by positivity)
    _ = _ := by unfold C; field_simp

/-- The threshold drift bound rounded at the precision of the geometric ledger. -/
theorem headEnergy_safe {H n c : ℕ} {V : Finset BWord} (hs : 3 ^ n ≤ 2 ^ H)
    (hv : V ⊆ safeHeads ((2 : ℝ) ^ c) H) (I : Finset ℕ) :
    (∑ d ∈ I, residueAvg n (fun y => headDensity n H V d y ^ 2)) ≤
      1 + ((c : ℝ) + 0.585) / 0.376 := by
  refine (head_collision_log hs (one_le_pow₀ (by norm_num)) hv I).trans (add_le_add_right ?_ _)
  have hlog : Real.log (3 / 2 * (2 : ℝ) ^ c) ≤ 0.4055 + 0.6932 * c := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_div (by norm_num) (by norm_num),
      Real.log_pow]
    have h₂ : Real.log 2 ≤ 0.6932 := by linarith only [Real.log_two_lt_d9]
    linarith only [Real.log_three_lt_d9, Real.log_two_gt_d9,
      mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg c)]
  have hden : (0.2616 : ℝ) ≤ 2 * headDrift := by linarith only [headDrift_lower]
  exact (div_le_div₀ (by positivity) hlog (by norm_num : (0 : ℝ) < 0.2616) hden).trans
    (by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      linarith only [Nat.cast_nonneg (α := ℝ) c])

end CollatzLocal.Narrow
end
