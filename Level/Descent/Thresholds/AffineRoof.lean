module

public import Level.Descent.Thresholds.AffineNear

/-!
# A shifted upper envelope for the affine correction

The gain of a suffix at least 80 units below the line fits under the
usual roof shifted by five steps and multiplied by (2/3)^5. For all
other suffixes the same roof pays at least one ninth of the gain.
-/

@[expose] public section
namespace CollatzLocal.Descent.Record.Affine

open Finset CollatzLocal.Rival CollatzLocal.Slide

noncomputable def shifted (j : ℕ) : ℝ := (32 / 243) * roof (j + 5)

theorem shifted_sum (t : ℕ) : ∑ j ∈ range t, shifted j ≤ 24.34 := by
  have h := roof_cap (5+t)
  rw [sum_range_add] at h
  have hv : ∑ j ∈ range 5, roof j = 3.1875 := by norm_num [sum_range_succ,roof]
  rw [hv] at h
  simp only [shifted, Nat.add_comm _ 5, ← mul_sum]
  linarith only [h]

variable {z x y t j : ℕ}

private theorem compare {m : ℕ} (h : 43 * (oddCount y j + m) ≤ 27 * (j + 5)) :
    (3 : ℝ) ^ m * gain y j ≤ 243 * shifted j := by
  have hh : oddCount y j + m ≤ 27 * (j+5) / 43 :=
    (Nat.le_div_iff_mul_le (by decide)).mpr (by rwa [mul_comm])
  rw [gain, ← mul_div_assoc, ← pow_add, add_comm m]
  refine (div_le_div_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hh) (by positivity : (0 : ℝ) ≤ 2^j)).trans_eq ?_
  rw [shifted, roof, pow_add]
  ring

private theorem split_gain (hl : Low 27 43 y j) :
    gain y j ≤ shifted j + 8 / 9 * (if Close y j then gain y j else 0) := by
  have ht : 43 * oddCount y j ≤ 27 * j := by simpa [advance] using hl.left (Nat.zero_le _)
  split
  · have hp := compare (y := y) (j := j) (m := 3) (by omega)
    linarith only [hp]
  · next h =>
      unfold Close at h
      have hp := compare (y := y) (j := j) (m := 5) (by omega)
      linarith only [hp]

theorem close_sum (hz : 2 ^ 16 ≤ z) (hs : Steep 27 43 z) (hp : Pinned z t x)
    (h : Low 27 43 x t) (he : advance x t = z) :
    (∑ j ∈ range t, if Close (back x t j) j then gain (back x t j) j else 0) ≤
      (z : ℝ) * harm (near z) := by
  let J := (range t).filter fun j => Close (back x t j) j
  have sub : J.image (back x t) ⊆ near z := by
    rw [image_subset_iff]
    intro j hj
    obtain ⟨hj,hc⟩ := mem_filter.mp hj
    exact member hz hp h he (mem_range.mp hj) hc
  have inj : Set.InjOn (back x t) J := fun _ hi _ hj =>
    injective hs h he (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1)
  rw [← sum_filter]
  apply le_trans _ (mul_le_mul_of_nonneg_left (harm_sub sub) (Nat.cast_nonneg _))
  rw [harm, sum_image inj, mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range.mp (mem_filter.mp hj).1
  obtain ⟨hl,hr⟩ := finish h he hj'.le
  have hpos : 0 < back x t j := lt_of_lt_of_le (by omega : 0 < z) (higher hz hl hr)
  have hc : gain (back x t j) j * (back x t j : ℝ) ≤ z := hr ▸ gain_le _ _
  rw [mul_one_div, le_div_iff₀ (Nat.cast_pos.mpr hpos)]
  exact hc

theorem centred_bound (hz : 2 ^ 16 ≤ z) (hs : Steep 27 43 z) (hp : Pinned z t x)
    (h : Low 27 43 x t) (he : advance x t = z) :
    4 * (z : ℝ) + 2 ≤ gain x t * (4 * x + 2) + (24.34 + 8 / 9 * (z * harm (near z))) := by
  have hs' (j : ℕ) (hj : j ∈ range t) := split_gain (finish h he (mem_range.mp hj).le).1
  have hu := sum_le_sum hs'
  rw [sum_add_distrib, ← mul_sum] at hu
  have hc := centred x t
  rw [he] at hc
  rw [hc]
  exact add_le_add (le_refl _) (hu.trans (add_le_add (shifted_sum t)
    (mul_le_mul_of_nonneg_left (close_sum hz hs hp h he) (by norm_num))))

end CollatzLocal.Descent.Record.Affine
end
