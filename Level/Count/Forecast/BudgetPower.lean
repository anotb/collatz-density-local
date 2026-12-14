module

public import Level.Count.Forecast.BudgetReplay
public import Level.Five.HarperPoint
public import Level.Five.HarperCube
import Mathlib.Analysis.MeanInequalities

/-!
# Expansion on a binary cube with an arbitrary ordered list of odd marks

A single integer polynomial test controls each real segment of the
binomial polygon. The multiplier and the initial translation are free.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset FourRoute.Harper

private noncomputable def upperLine (s t B z x : ℝ) : ℝ :=
  (s * x + t * z) * B ^ (t / (s + t)) / ((s + t) * z ^ (t / (s + t)))

private theorem power_upper {s t B z x : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hB : 0 < B) (hz : 0 < z) (hx : 0 ≤ x) :
    (x / B) ^ (s / (s + t)) ≤ upperLine s t B z x / B := by
  have hsum : s / (s + t) + t / (s + t) = 1 := by
    rw [← add_div, div_self (by positivity)]
  have h := Real.geom_mean_le_arith_mean2_weighted
    (by positivity : (0 : ℝ) ≤ s / (s + t))
    (by positivity : (0 : ℝ) ≤ t / (s + t)) hx hz.le hsum
  have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ s + t by positivity)
  field_simp at h'
  unfold upperLine
  rw [Real.div_rpow hx hB.le, div_le_div_iff₀ (Real.rpow_pos_of_pos hB _) hB,
    div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc (s * x + t * z),
    ← Real.rpow_add hB, add_comm (t / (s + t)), hsum, Real.rpow_one]
  convert mul_le_mul_of_nonneg_right h' hB.le using 1 <;> ring

private theorem clear_exp {s t : ℕ} (hs : 0 < s) {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((t : ℝ) / (s + t))) ^ (s + t) = x ^ t := by
  rw [← Real.rpow_mul_natCast hx, Nat.cast_add, div_mul_cancel₀ _ (by positivity),
    Real.rpow_natCast]

private theorem pass_upper {m s t x y z : ℕ} (hs : 0 < s) (hz : 0 < z)
    (h : tangentPass m s t x y z) :
    upperLine s t (2 ^ m) z x ≤ (y : ℝ) := by
  have hz' : (0 : ℝ) < z := by exact_mod_cast hz
  unfold upperLine
  rw [div_le_iff₀ (by positivity), ← mul_assoc (y : ℝ), mul_comm (y : ℝ)]
  apply le_of_pow_le_pow_left₀ (n := s + t) (by positivity) (by positivity)
  rw [mul_pow, clear_exp hs (by positivity), mul_pow, clear_exp hs hz'.le]
  unfold tangentPass at h
  exact_mod_cast h

private theorem line_mix (s t B z x y u : ℝ) :
    upperLine s t B z ((1 - u) * x + u * y) =
      (1 - u) * upperLine s t B z x + u * upperLine s t B z y := by
  unfold upperLine
  ring

/-- Power bound on the entire real polygon above volume one. -/
theorem checked_polygon {m r s t : ℕ} (h : cubeCheck m r s t = true)
    {x : ℝ} (hx : 1 ≤ x) (hx' : x ≤ 2 ^ m) :
    (x / 2 ^ m) ^ ((s : ℝ) / (s + t)) ≤ curve m r x / 2 ^ m := by
  obtain ⟨hm, hs, ht, hseg⟩ := cubeCheck_spec h
  obtain ⟨i, hi, hi', u, hu, hu', rfl⟩ := point_exists_real hm hx hx'
  obtain ⟨z, hz, h0, h1⟩ := hseg i hi hi'
  refine (power_upper (by positivity) (by positivity) (by positivity)
    (Nat.cast_pos.mpr hz) (zero_le_one.trans hx)).trans ?_
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [curve_point m r i hi hu hu', point, line_mix, point, show i + r + 1 = i + 1 + r by omega]
  exact add_le_add (mul_le_mul_of_nonneg_left (pass_upper hs hz h0) (sub_nonneg.mpr hu'))
    (mul_le_mul_of_nonneg_left (pass_upper hs hz h1) hu)

/-- Every admissible translated cube expansion recovers t/(s+t) of the log deficit. -/
def CubeGain (m r s t : ℕ) : Prop :=
  ∀ {b e : ℤ} {c : ℕ → ℤ}, Odd b → (∀ i, Odd (c i)) →
    ∀ {X Y : Finset ℕ}, X ⊆ range (2 ^ m) → Y ⊆ range (2 ^ m) →
      Covers m r b e c X Y →
      ((X.card : ℝ) / 2 ^ m) ^ ((s : ℝ) / (s + t)) ≤ (Y.card : ℝ) / 2 ^ m

theorem checked_cube {m r s t : ℕ} (h : cubeCheck m r s t = true) :
    CubeGain m r s t := by
  intro b e c hb hc X Y hX hY hcvr
  have hs := (cubeCheck_spec h).2.1
  rcases Nat.eq_zero_or_pos X.card with hx | hx
  · rw [hx, Nat.cast_zero, zero_div, Real.zero_rpow (by positivity)]
    positivity
  have hX' := (card_le_card hX).trans_eq (card_range _)
  exact (checked_polygon h (by exact_mod_cast show 1 ≤ X.card from hx)
    (by exact_mod_cast hX')).trans
    (div_le_div_of_nonneg_right (covers_curve hb hc hX hY hcvr) (by positivity))

end CollatzLocal.Narrow
end
