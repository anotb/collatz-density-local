module

public import Level.Five.HeadCollisionDefs
public import Level.Five.EarlyPack
import Level.Five.ClassWordCode
import Level.Five.ClassWordNum

/-!
# Conditional head histograms on the 41-trit cylinder

A head of fixed count has an injective cleared numerator. The packing
estimate uses the entire head offset, so it applies also to counts above
the precision of the histogram.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five FourRoute

variable {n H d : ℕ} {A : Finset BWord} {α : BWord → ℝ}

noncomputable def conditionalHead (n H : ℕ) (A : Finset BWord) (α : BWord → ℝ)
    (x : ResidueGroup (n - 41)) : ℝ :=
  (3 * 2 ^ 65 : ℝ) * 3 ^ n / 2 ^ H * ∑ w ∈ A,
    if headResidue n w = ↑(23967703934892055739 + 3 ^ 41 * x.val : ℕ) then α w else 0

private theorem int_code (n : ℕ) (w : BWord) :
    ((classNum w : ℤ) : ResidueGroup n) = 2 ^ w.length * headResidue n w := by
  have h : boff w * 2 ^ w.length = ((classNum w : ℤ) : ℚ) := by
    rw [Int.cast_natCast, classNum_eq]
  rw [headResidue, dyadicRed_boff n w h, mul_left_comm,
    two_pow_mul_inv_two_pow, mul_one]

theorem head_strip_mass {a b : ℝ} (hb : 0 ≤ b)
    (hA : ∀ w ∈ A, w.length = H ∧ ones w = d ∧
      a ≤ (boff w : ℝ) ∧ (boff w : ℝ) ≤ a + b)
    (hα : ∀ w ∈ A, α w ≤ 1) (y : ResidueGroup n) :
    (∑ w ∈ A, if headResidue n w = y then α w else 0) ≤
      b * 2 ^ H / 3 ^ n + 1 := by
  let c (w : BWord) : ℤ := classNum w
  have hs (s : ℤ) (hs : s ∈ A.image c) :
      a * 2 ^ H ≤ (s : ℝ) ∧ (s : ℝ) ≤ a * 2 ^ H + b * 2 ^ H := by
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hs
    have h := congrArg (fun x : ℚ => (x : ℝ)) (classNum_eq w)
    push_cast at h
    obtain ⟨hl, _, hlo, hhi⟩ := hA w hw
    unfold c
    rw [Int.cast_natCast, h, hl, ← add_mul]
    exact ⟨mul_le_mul_of_nonneg_right hlo (by positivity),
      mul_le_mul_of_nonneg_right hhi (by positivity)⟩
  rw [← sum_filter]
  calc
    _ ≤ ∑ _w ∈ A with headResidue n _w = y, (1 : ℝ) :=
      sum_le_sum fun w hw => hα w (mem_filter.mp hw).1
    _ ≤ (((A.image c).filter fun s : ℤ => (s : ResidueGroup n) = 2 ^ H * y).card : ℝ) := by
      rw [sum_const, nsmul_eq_mul, mul_one]
      apply Nat.cast_le.mpr
      refine card_le_card_of_injOn c ?_ ?_
      · intro w hw
        obtain ⟨hw, hy⟩ := mem_filter.mp hw
        exact mem_filter.mpr ⟨mem_image_of_mem c hw, by
          unfold c
          rw [int_code, (hA w hw).1, hy]⟩
      · intro u hu v hv he
        obtain ⟨lu, du, _⟩ := hA u (mem_filter.mp hu).1
        obtain ⟨lv, dv, _⟩ := hA v (mem_filter.mp hv).1
        exact classNum_inj (lu.trans lv.symm) (du.trans dv.symm) (Int.ofNat_inj.mp he)
    _ ≤ _ := card_filter_cast_eq_le _ (by positivity) hs _

theorem conditionalHead_nonneg (hα : ∀ w ∈ A, 0 ≤ α w)
    (x : ResidueGroup (n - 41)) : 0 ≤ conditionalHead n H A α x := by
  unfold conditionalHead
  refine mul_nonneg (by positivity) (sum_nonneg fun w hw => ?_)
  split
  · exact hα w hw
  · exact le_rfl

theorem conditionalHead_cap (hn : 41 ≤ n) (hH : 317 * n ≤ 200 * (H - 77))
    (hA : ∀ w ∈ A, w.length = H ∧ ones w = d ∧ 59 / 64 ≤ (boff w : ℝ) ∧
      (boff w : ℝ) ≤ 59 / 64 + 1 / 2 ^ 67 + 1 / 2 ^ 79)
    (hα : ∀ w ∈ A, α w ≤ 1) (x : ResidueGroup (n - 41)) :
    conditionalHead n H A α x ≤ 0.751 := by
  have h := dyadic_margin (d := n) (s := H) (c := 77) (by omega)
  simp only [add_assoc] at hA
  have hc := head_strip_mass (b := (1 : ℝ) / 2 ^ 67 + 1 / 2 ^ 79)
    (by positivity) hA hα (↑(23967703934892055739 + 3 ^ 41 * x.val : ℕ) : ResidueGroup n)
  unfold conditionalHead
  refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans ?_
  rw [mul_add, mul_one,
    show (3 * 2 ^ 65 : ℝ) * 3 ^ n / 2 ^ H * ((1 / 2 ^ 67 + 1 / 2 ^ 79) * 2 ^ H / 3 ^ n) =
      (3 * 2 ^ 65 : ℝ) * (1 / 2 ^ 67 + 1 / 2 ^ 79) by field_simp,
    mul_div_assoc]
  linarith only [h]

theorem conditionalHead_energy (hn : 41 ≤ n) (hH : 317 * n ≤ 200 * (H - 77))
    (hA : ∀ w ∈ A, w.length = H ∧ ones w = d ∧ 59 / 64 ≤ (boff w : ℝ) ∧
      (boff w : ℝ) ≤ 59 / 64 + 1 / 2 ^ 67 + 1 / 2 ^ 79)
    (hα : ∀ w ∈ A, 0 ≤ α w ∧ α w ≤ 1) :
    residueAvg (n - 41) (fun x => conditionalHead n H A α x ^ 2) ≤
      0.751 * residueAvg (n - 41) (conditionalHead n H A α) := by
  refine (residueAvg_mono (g := fun x => 0.751 * conditionalHead n H A α x) ?_).trans_eq ?_
  · intro x
    rw [sq]
    exact mul_le_mul_of_nonneg_right (conditionalHead_cap hn hH hA (fun w hw => (hα w hw).2) x)
      (conditionalHead_nonneg (fun w hw => (hα w hw).1) x)
  · rw [residueAvg_def, residueAvg_def, ← mul_sum, mul_left_comm]

end CollatzLocal.Narrow
end
