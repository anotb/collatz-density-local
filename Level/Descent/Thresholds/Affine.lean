module

public import Level.Descent.Thresholds.AffineRoof

/-!
# The harmonic cost of the affine correction at a final minimum

For a given receiver, time and odd count, bound the source interval
using the shifted roof and the reciprocal mass of the nearby states.
The latter are disjoint across different receivers. After aggregation
the coefficient is at most 5.
-/

@[expose] public section
namespace CollatzLocal.Descent.Record

open Finset CollatzLocal.Rival CollatzLocal.Slide

noncomputable def affinePrice (z : ℕ) : ℝ := 2.8 / z + 0.112 * harm (Affine.near z)

theorem affine_nonneg (z : ℕ) : 0 ≤ affinePrice z := by
  have := harm_nonneg (Affine.near z)
  unfold affinePrice
  positivity

private theorem room {z : ℕ} (hz : 2 ^ 16 ≤ z) :
    5.59 + 2 / 9 * z * harm (Affine.near z) ≤ 2 * ((z : ℝ) - 47) * affinePrice z := by
  have hl : (65536 : ℝ) ≤ z := by exact_mod_cast hz
  have hp : (0 : ℝ) < z := by linarith
  rw [affinePrice, mul_add]
  apply add_le_add
  · rw [← mul_div_assoc, le_div_iff₀ hp]
    linarith
  · rw [← mul_assoc (2 * ((z : ℝ)-47))]
    exact mul_le_mul_of_nonneg_right (by linarith) (harm_nonneg _)

theorem pin_affine {z t k : ℕ} {S : Finset ℕ}
    (hz : 2 ^ 16 ≤ z) (zu : z < 2 ^ 1101) (hs : Steep 27 43 z)
    (h : ∀ x ∈ S, Pinned z t x ∧ oddCount x t = k ∧ Low 27 43 x t ∧ advance x t = z) :
    harm S ≤ affinePrice z := by
  rcases S.eq_empty_or_nonempty with h0|ne
  · rw [h0,harm,sum_empty]
    exact affine_nonneg z
  let a := S.min' ne
  let b := S.max' ne
  have ha : a ∈ S := min'_mem S ne
  have hb : b ∈ S := max'_mem S ne
  obtain ⟨pa,ka,la,ea⟩ := h a ha
  obtain ⟨pb,kb,_,_⟩ := h b hb
  have zb := pb.2.2.2.2.1
  rw [show gain b t = gain a t by rw [gain,gain,ka,kb]] at zb
  have apos : 0 < (a : ℝ) := Nat.cast_pos.mpr pa.1.pos
  have gpos := gain_pos a t
  have hl : (65536 : ℝ) ≤ z := by exact_mod_cast hz
  have small : gain a t ≤ 0.001 := by
    have hh : 1000 * z ≤ a := by
      apply le_trans _ pa.2.1
      apply (Nat.mul_le_mul_left 1000 zu.le).trans
      decide +kernel
    have he : (1000 : ℝ) * z ≤ a := by exact_mod_cast hh
    apply le_of_mul_le_mul_right _ apos
    linarith only [he,pa.2.2.2.2.1]
  have width : 2 * (S.card : ℝ) + a ≤ b + 2 := by
    exact_mod_cast parity_size (S := S) (a := a) (b := b)
      (fun x hx => ⟨(h _ hx).1.1, min'_le _ _ hx, le_max' _ _ hx⟩)
      (min'_le _ _ hb) pa.1 pb.1
  have aff := Affine.centred_bound hz hs pa la ea
  have mul : 2 * (S.card : ℝ) * ((z : ℝ) - 47) ≤
      (5.59 + 2 / 9 * z * harm (Affine.near z)) * a := by
    calc
      _ ≤ 2 * (S.card : ℝ) * (gain a t * a) :=
        mul_le_mul_of_nonneg_left (by linarith only [pa.2.2.2.2.2]) (by positivity)
      _ = ((2 * (S.card : ℝ) + a) * gain a t - a * gain a t) * a := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ apos.le
        linarith only [mul_le_mul_of_nonneg_right width gpos.le,aff,zb,small]
  calc
    harm S ≤ ∑ _x ∈ S, 1 / (a : ℝ) := by
      refine sum_le_sum fun x hx => one_div_le_one_div_of_le apos ?_
      exact Nat.cast_le.mpr (min'_le _ _ hx)
    _ = (S.card : ℝ) / a := by rw [sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ _ := by
      rw [div_le_iff₀ apos]
      apply le_of_mul_le_mul_left _ (show 0 < 2 * ((z : ℝ) - 47) by linarith only [hl])
      linarith only [mul,mul_le_mul_of_nonneg_right (room hz) apos.le]

theorem affine_total {n : ℕ} {S : Finset ℕ}
    (h : ∀ z ∈ S, 2 ^ (n + 4) ≤ z ∧ z % 3 ≠ 0 ∧ Steep 27 43 z) :
    ∑ z ∈ S, affinePrice z ≤ 5 * (0.494 * price 27 43 n) := by
  have h1 := receiver_price (p := 27) (q := 43) (by decide) h
  have h2 := Affine.near_price h
  have h3 := harm_nonneg S
  have he : ∑ z ∈ S, affinePrice z =
      2.8 * harm S + 0.112 * ∑ z ∈ S, harm (Affine.near z) := by
    rw [harm, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun z _ => by rw [affinePrice, mul_one_div]
  rw [he]
  linarith only [h1,h2,h3]

end CollatzLocal.Descent.Record
end
