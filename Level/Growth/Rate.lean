module

public import Level.Growth.Expansion

/-!
# An integer certificate for the increase of a sumset

R, L, G and Z are in billionths. The last test uses
(1 + z/256)^256 ≤ exp z. This keeps the cost of the geometric
series close to its logarithm even when the ratio is large.
-/

@[expose] public section
namespace FourRoute.Wide

open Finset Real
open scoped Pointwise
open Route (P loss)

def PriceCheck (a m R L Z G : ℕ) : Prop :=
  0 < R ∧ R < 1000000000 ∧ 0 < G ∧ G < 7 * L ∧
  8 * R * 1000000000 * (21 * G + 2000 + Z) <
    (1000000000 - R) * (8 * R * (a * 1000000) - (m + 10080) * L * L) ∧
  7 * L * 256000000000 ^ 256 ≤ (7 * L - G) * (256000000000 + Z) ^ 256

instance (a m R L Z G : ℕ) : Decidable (PriceCheck a m R L Z G) := by
  unfold PriceCheck
  infer_instance

private theorem cap {L G Z : ℝ} (hp : 0 ≤ Z) (hG : G < 7 * L)
    (h : 7 * L * 256000000000 ^ 256 ≤ (7 * L - G) * (256000000000 + Z) ^ 256) :
    1 + G / 1000000000 / (7 * (L / 1000000000) - G / 1000000000) ≤ exp (Z / 1000000000) := by
  have ht : 0 < 7 * L - G := sub_pos.mpr hG
  have he : 1 + G / 1000000000 / (7 * (L / 1000000000) - G / 1000000000) =
      7 * L / (7 * L - G) := by
    rw [show 7 * (L / 1000000000) - G / 1000000000 = (7*L-G)/1000000000 by ring,
      div_div_div_cancel_right₀ (by norm_num : (1000000000 : ℝ) ≠ 0)]
    field_simp
    ring
  rw [he]
  have h' : 7 * L / (7 * L - G) ≤ ((256000000000 + Z) / 256000000000) ^ 256 := by
    rw [div_pow, div_le_div_iff₀ ht (by positivity), mul_comm _ (7 * L - G)]
    exact h
  refine h'.trans ?_
  have hg : (256000000000 + Z) / 256000000000 ≤ exp (Z / 256000000000) := by
    convert Real.add_one_le_exp (Z / 256000000000) using 1
    ring
  refine (pow_le_pow_left₀ (by positivity) hg 256).trans_eq ?_
  rw [← exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem price_clear {a M R L Z G : ℝ} (hR : 0 < R)
    (hc : 8 * R * 1000000000 * (21 * G + 2000 + Z) <
      (1000000000 - R) * (8 * R * (a * 1000000) - M * L * L)) :
    (1 - R / 1000000000) * M * (L / 1000000000) ^ 2 / (8 * (R / 1000000000)) +
      21 * (G / 1000000000) + Z / 1000000000 + 0.000002 <
      (1 - R / 1000000000) * (a / 1000) := by
  have hx : (1 - R / 1000000000) * (a / 1000) -
      (1 - R / 1000000000) * M * (L / 1000000000) ^ 2 / (8 * (R / 1000000000)) =
      (1000000000 - R) * (8 * R * (a * 1000000) - M * L * L) / (8 * R * 1000000000 ^ 2) := by
    field_simp
    ring
  have h : 21 * (G / 1000000000) + Z / 1000000000 + 0.000002 <
      (1000000000 - R) * (8 * R * (a * 1000000) - M * L * L) / (8 * R * 1000000000 ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    convert hc using 1
    ring
  rw [← hx] at h
  linarith only [h]

private theorem cast_price {L G Z B : ℕ} (hG : G ≤ 7 * L)
    (hz : 7 * L * B ^ 256 ≤ (7 * L - G) * (B + Z) ^ 256) :
    (7 : ℝ) * L * (B : ℝ) ^ 256 ≤ (7 * L - G) * ((B : ℝ) + Z) ^ 256 := by
  have hh := (Nat.cast_le (α := ℝ)).mpr hz
  push_cast [Nat.cast_sub hG] at hh
  exact hh

theorem PriceCheck.valid {a m R L Z G : ℕ} (h : PriceCheck a m R L Z G) :
    let ρ := (R : ℝ) / 1000000000
    let t := (L : ℝ) / 1000000000
    let g := (G : ℝ) / 1000000000
    let z := (Z : ℝ) / 1000000000
    0 < ρ ∧ ρ < 1 ∧ g < 7 * t ∧ 1 + g / (7 * t - g) ≤ exp z ∧
      (1 - ρ) * ((m + 10080 : ℕ) : ℝ) * t ^ 2 / (8 * ρ) + 21 * g + z + 0.000002 <
        (1 - ρ) * ((a : ℝ) / 1000) := by
  obtain ⟨hR, hR₁, _, hG, hc, hz⟩ := h
  have hsub : (m + 10080) * L * L ≤ 8 * R * (a * 1000000) := by
    by_contra! hbad
    rw [Nat.sub_eq_zero_of_le hbad.le, mul_zero] at hc
    exact Nat.not_lt_zero _ hc
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have hG' : (G : ℝ) < 7 * L := by exact_mod_cast hG
  have hR₁' : (R : ℝ) < 1000000000 := by exact_mod_cast hR₁
  refine ⟨by positivity, by linarith only [hR₁'], by linarith only [hG'], ?_, ?_⟩
  · have hh := cast_price hG.le hz
    rw [show ((256000000000 : ℕ) : ℝ) = 256000000000 by norm_num] at hh
    exact cap (by positivity) hG' hh
  · have hc' := (Nat.cast_lt (α := ℝ)).mpr hc
    push_cast [Nat.cast_sub hR₁.le, Nat.cast_sub hsub] at hc'
    push_cast
    exact price_clear hR' hc'

/-- The integer test ensures a strict log increment for both signs of the shifts. -/
theorem PriceCheck.growth {a m R L Z G n : ℕ} (h : PriceCheck a m R L Z G)
    (hn : 60000 ≤ n) (hm : 317 * n ≤ 200 * (m - 22))
    {T A : Finset (ZMod (P n))} (hr : Realizes n m T ∨ Realizes n m (-T))
    (ha : A.Nonempty) (hd : (a : ℝ) / 1000 ≤ loss n A.card) :
    (G : ℝ) / 1000000000 < log ((A + T).card / (A.card : ℝ)) := by
  obtain ⟨hρ, hρ₁, hgap, hz, hc⟩ := h.valid
  by_contra! hbound
  apply (not_le_of_gt (hc.trans_le (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hρ₁.le))))
  rcases hr with hr | hr
  · exact price_growth_le hn hm hr ha hρ hρ₁ hbound hgap hz
  · have hneg := price_growth_neg_le hn hm hr ha hρ hρ₁
      (g := (G : ℝ) / 1000000000) (t := (L : ℝ) / 1000000000) (z := (Z : ℝ) / 1000000000)
    rw [neg_neg] at hneg
    exact hneg hbound hgap hz

theorem PriceCheck.drop {a m R L Z G n : ℕ} (h : PriceCheck a m R L Z G)
    (hn : 60000 ≤ n) (hm : 317 * n ≤ 200 * (m - 22))
    {T A : Finset (ZMod (P n))} (hr : Realizes n m T ∨ Realizes n m (-T))
    (ha : A.Nonempty) (hd : (a : ℝ) / 1000 ≤ loss n A.card) :
    loss n (A + T).card + (G : ℝ) / 1000000000 < loss n A.card := by
  have hT : T.Nonempty := by
    rcases hr with hr | hr
    · exact hr.1
    · simpa only [neg_neg] using hr.1.neg
  have hg := h.growth hn hm hr ha hd
  rw [← price_loss_drop hT ha] at hg
  linarith only [hg]

end FourRoute.Wide
end
