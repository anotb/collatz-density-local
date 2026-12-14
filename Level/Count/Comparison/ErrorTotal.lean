module

public import Level.Count.Comparison.ErrorWindow
public import Level.Count.Comparison.ActivePair

/-!
# The scalar comparison with bookings

The q-trit functions share the same parent histogram. Replacing the
projection keeps the old windows. The remaining change is nonnegative
before subtraction and integrates to the lost fair mass of those tails.
Booking a child moves its mass out of the active sum but leaves the
current comparison unchanged.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active

variable {j n q t : ℕ} {A : Finset BWord} {α : BWord → ℝ}

theorem law_mean (hj : j + n ≤ 259) (hn : d (j + n) - d j ≤ q) (S : ℕ) :
    residueAvg q (law j n q S) = bmass (tails j n S) :=
  residueAvg_sum_bT_refDensity _ (fun _ hw => (tails_count hj hw).trans_le hn)

private theorem test_deletion {f g a : ResidueGroup q → ℝ}
    (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 0.376) (h : ∀ x, g x ≤ f x) :
    |residueAvg q (fun x => a x * f x) - residueAvg q (fun x => a x * g x)| ≤
      0.376 * (residueAvg q f - residueAvg q g) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (residueAvg_mono (fun x =>
    mul_le_mul_of_nonneg_left (h x) (ha x).1))), ← residueAvg_sub, ← residueAvg_sub]
  refine (residueAvg_mono (g := fun x => 0.376 * (f x - g x)) ?_).trans_eq ?_
  · intro x
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_right (ha x).2 (sub_nonneg.mpr (h x))
  · rw [residueAvg_def, residueAvg_def, ← mul_sum, mul_left_comm]

theorem deletion_loss (hA : Seed A) (hα : Weighted A α) (ht : 1 ≤ t) (hj : j < 256) :
    |(∑ S ∈ window j, residueAvg (nextQ j) (fun x =>
      hist A α t j (nextQ j) S x * law j (look j) (nextQ j) S x)) -
      (M A α t (j+1) + drops A α t j)| ≤ endpointCost j := by
  have hlo : look j ≤ 1 + look (j+1) := by unfold look; omega
  have hhi : 1 + look (j+1) ≤ 3 := by have := look_le (j+1); omega
  have hq : d (j + (1 + look (j+1))) - d j ≤ nextQ j :=
    Nat.sub_le_sub_right (d_le (j := j+4) (by omega) (by omega)) _
  have h₀ : j + (1 + look (j+1)) ≤ 259 := by omega
  have h₁ : j + look j ≤ 259 := by omega
  rw [M_next_hist hA α t hj, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (window_debit hj))
  rw [mul_sum]
  refine sum_le_sum fun S _ => ?_
  have hh (x : ResidueGroup (nextQ j)) : 0 ≤ hist A α t j (nextQ j) S x ∧
      hist A α t j (nextQ j) S x ≤ 0.376 :=
    ⟨hist_nonneg hα hj.le _ _ S x, hist_cap hA hα ht hj le_rfl S x⟩
  have h := test_deletion hh (law_anti hlo h₀ hq S)
  rwa [law_mean h₁ ((q_look hj.le).trans (cur_le_next hj)), law_mean h₀ hq] at h

theorem error_total (hA : Seed A) (hα : Weighted A α) (ht : 1 ≤ t)
    (hj : j < 256) (hp : ErrorPrice j) :
    |total A α t (j+1) - total A α t j| ≤
      forecastE j * √(B A α t j) + forecastF j := by
  obtain ⟨E, b, he, hc, hr⟩ := hp
  rw [total_diff]
  have hd := deletion_loss hA hα ht hj
  refine error_step (cur_le_next hj) (fun S _ x =>
    ⟨hist_nonneg hα hj.le t (nextQ j) S x, hist_cap hA hα ht hj le_rfl S x⟩)
    he (B_hist hA α t hj.le (nextQ j)) (M_hist hA α t hj) ?_ hc
    ((add_le_add_right hd _).trans hr)
  rw [sub_sub_cancel]

end CollatzLocal.Narrow
end
