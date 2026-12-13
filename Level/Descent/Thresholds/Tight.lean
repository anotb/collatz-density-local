module

public import Level.Descent.Density.Pin

/-! The additive correction at a small receiver costs at most 24 units. -/

@[expose] public section
namespace CollatzLocal.Descent.Record
open Finset CollatzPosDens.Level.FixedTime

open CollatzLocal.Rival CollatzLocal.Slide

variable {z t k : ℕ} {S : Finset ℕ}

theorem pin_tight (hz : 8192 ≤ z) (zu : z < 2 ^ 1101)
    (h : ∀ x ∈ S, Pinned z t x ∧ oddCount x t = k) :
    harm S ≤ 24 / (z : ℝ) := by
  rcases S.eq_empty_or_nonempty with h0|ne
  · rw [h0, harm, sum_empty]
    exact div_nonneg (by norm_num) (Nat.cast_nonneg _)
  let a := S.min' ne
  let b := S.max' ne
  have ha : a ∈ S := min'_mem S ne
  have hb : b ∈ S := max'_mem S ne
  obtain ⟨⟨oa,_,_,_,_,za⟩,ka⟩ := h a ha
  obtain ⟨⟨ob,_,_,_,zb,_⟩,kb⟩ := h b hb
  have hb' : gain b t = gain a t := by rw [gain, gain, ka, kb]
  rw [hb'] at zb
  have apos : 0 < (a : ℝ) := Nat.cast_pos.mpr oa.pos
  have gpos := gain_pos a t
  have zpos : (0 : ℝ) < z := Nat.cast_pos.mpr (by omega)
  have small : gain a t ≤ 1 / 4 := by
    have hh : 4 * z ≤ a := by
      have hh : 4 * z ≤ 2 ^ 218000 := by
        apply (Nat.mul_le_mul_left 4 zu.le).trans
        decide +kernel
      exact hh.trans (h a ha).1.2.1
    have he : (4 : ℝ) * z ≤ a := by exact_mod_cast hh
    apply le_of_mul_le_mul_right _ apos
    linarith only [he, (h a ha).1.2.2.2.2.1]
  have width : 2 * (S.card : ℝ) + a ≤ b + 2 := by
    exact_mod_cast parity_size (S := S) (a := a) (b := b)
      (fun x hx => ⟨(h _ hx).1.1, min'_le _ _ hx, le_max' _ _ hx⟩)
      (min'_le _ _ hb) oa ob
  have mul : 2 * (S.card : ℝ) * ((z : ℝ) - 47) ≤ 47.5 * (a : ℝ) := by
    calc
      _ ≤ 2 * (S.card : ℝ) * (gain a t * a) :=
        mul_le_mul_of_nonneg_left (by linarith only [za]) (by positivity)
      _ = ((2 * (S.card : ℝ) + a) * gain a t - a * gain a t) * a := by ring
      _ ≤ 47.5 * (a : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ apos.le
        linarith only [mul_le_mul_of_nonneg_right width gpos.le, za, zb, small]
  have room : 47.5 * z ≤ 2 * 24 * ((z : ℝ) - 47) := by
    have : (8192 : ℝ) ≤ z := by exact_mod_cast hz
    linarith
  calc
    harm S ≤ ∑ _x ∈ S, 1 / (a : ℝ) := by
      refine sum_le_sum fun x hx => one_div_le_one_div_of_le apos ?_
      exact Nat.cast_le.mpr (min'_le _ _ hx)
    _ = (S.card : ℝ) / a := by rw [sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ _ := by
      rw [div_le_div_iff₀ apos zpos]
      apply le_of_mul_le_mul_right _ (show 0 < 2 * ((z : ℝ) - 47) by
        have : (8192 : ℝ) ≤ z := by exact_mod_cast hz
        linarith)
      linarith only [mul_le_mul_of_nonneg_right mul zpos.le,
        mul_le_mul_of_nonneg_right room apos.le]

end CollatzLocal.Descent.Record
end
