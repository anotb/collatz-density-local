module

public import Level.Count.Delay.DelayedTariff
public import Level.Count.Power.PowerBound
public import Level.Count.Shift.WalshCaps

/-!
# Orbit estimates on a retained interval of counts

Each Walsh degree uses Cauchy at its certified energy. In the three
lowest degrees the contribution above either threshold can also be
charged at the largest weight in the interval.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed
open Finset Five FourRoute.Harper
noncomputable section

variable {n i M L x : ℕ} {b : ZMod (2 ^ 16)} {F : ℕ → ℝ} {S Q T : ℝ}

private theorem capped_sum (hn : n ≤ 287) (hf : ∀ l ≤ n, 0 ≤ F l)
    (hs : ∑ l ∈ range (n + 1), F l ≤ S) (ht : ∀ l ≤ n, F l ≤ T)
    {g : ℕ → ℝ} {a c : ℝ} (ha : 0 ≤ a)
    (hc : ∑ j ∈ range 288, max 0 (g j - a) ≤ c) :
    ∑ j ∈ range (n + 1), g j * F j ≤ a * S + c * T := by
  have ht' : 0 ≤ T := (hf 0 (Nat.zero_le _)).trans (ht 0 (Nat.zero_le _))
  have hc' : ∑ j ∈ range (n + 1), max 0 (g j - a) ≤ c :=
    (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : n + 1 ≤ 288))
      (fun _ _ _ => le_max_left _ _)).trans hc
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hs ha)
    (mul_le_mul_of_nonneg_right hc' ht'))
  rw [mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range_succ_iff.mp hj
  have he := mul_le_mul (le_max_right 0 (g j - a)) (ht j hj') (hf j hj') (le_max_left _ _)
  linarith only [he]

theorem orbit_cost (hi : i < 16) (hn : n ≤ 287) (hb : IsUnit b)
    (hf : ∀ l ≤ n, 0 ≤ F l) (hs : ∑ l ∈ range (n + 1), F l ≤ S)
    (hq : ∑ l ∈ range (n + 1), F l ^ 2 ≤ Q) (ht : ∀ l ≤ n, F l ≤ T) :
    ∑ l ∈ range (n + 1), ‖Kraw.U 15 i (b * 3 ^ l)‖ * F l ≤ swing i S Q T := by
  have hE := (Orbit.verified.bound.mono (by omega : n ≤ 400)) b hb i (by omega)
  have hp : 0 ≤ Orbit.energy i := (sum_nonneg fun _ _ => sq_nonneg _).trans hE
  have he := Real.le_sqrt_of_sq_le
    ((sum_mul_sq_le_sq_mul_sq (range (n + 1)) (fun l => ‖Kraw.U 15 i (b * 3 ^ l)‖) F).trans
      (mul_le_mul hE hq (sum_nonneg fun _ _ => sq_nonneg _) hp))
  rw [swing]
  split
  · rename_i h
    exact le_min he (le_min
      (capped_sum hn hf hs ht (by unfold Orbit.floorA; positivity) (Orbit.localAbs i h hb))
      (capped_sum hn hf hs ht (by unfold Orbit.floorB; positivity) (Orbit.localAbsB i h hb)))
  exact he

private theorem signed_sum (hm : 16 ≤ M) (hb : IsUnit b) (l : ℕ) :
    ‖Kraw.countMass M 15 l b‖ ≤
      ∑ i ∈ range 16, ‖Kraw.U 15 i (b * 3 ^ l)‖ * |kernel M i l| := by
  rw [Kraw.countMass_eq hm _ hb, mul_sum]
  refine (norm_sum_le _ _).trans_eq ?_
  refine sum_congr rfl fun i _ => ?_
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, kernel, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

theorem interval_cost (hm : 16 ≤ M) (hn : n ≤ 287) (hb : IsUnit b)
    {S Q T : ℕ → ℝ}
    (hs : ∀ i < 16, ∑ l ∈ range (n + 1), |kernel M i (L + l)| * price (x + L + l) ≤ S i)
    (hq : ∀ i < 16,
      ∑ l ∈ range (n + 1), (|kernel M i (L + l)| * price (x + L + l)) ^ 2 ≤ Q i)
    (ht : ∀ i < 16, ∀ l ≤ n, |kernel M i (L + l)| * price (x + L + l) ≤ T i) :
    ∑ l ∈ range (n + 1), ‖Kraw.countMass M 15 (L + l) b‖ * price (x + L + l) ≤
      ∑ i ∈ range 16, swing i (S i) (Q i) (T i) := by
  refine (sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (signed_sum hm hb (L + l))
    (price_pos _).le).trans ?_
  simp only [sum_mul, mul_assoc, pow_add]
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  simp only [← mul_assoc b]
  exact orbit_cost hi' hn (hb.mul ((Kraw.three_unit _).pow L))
    (fun l _ => mul_nonneg (abs_nonneg _) (price_pos _).le) (hs _ hi') (hq _ hi') (ht _ hi')

private theorem partition (hl : L + n ≤ M) (g : ℕ → ℝ) :
    ∑ l ∈ range (M + 1), g l = (∑ l ∈ range (n + 1), g (L + l)) +
    ∑ l ∈ range (M + 1), if L ≤ l ∧ l ≤ L + n then 0 else g l := by
  have he : (range (M + 1)).filter (fun l => L ≤ l ∧ l ≤ L + n) =
      (range (n + 1)).image (fun l => L + l) := by
    ext j
    simp only [mem_filter, mem_image, mem_range]
    constructor
    · intro hj
      exact ⟨j - L, by omega, by omega⟩
    rintro ⟨i, hi, rfl⟩
    omega
  rw [← sum_image (show Set.InjOn (fun l => L + l) ↑(range (n + 1)) from
    fun _ _ _ _ h => Nat.add_left_cancel h), ← he, sum_filter, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by split <;> simp

theorem Fare.of_sums : SumsRule := by
  intro M x L n B D S Q T hm hn hl hs hq ht hd hb b hu z hz
  let g (l : ℕ) := min (Swap.p M l)
    (‖Kraw.countMass M 15 l b‖ + z * (ball M l : ℝ) / 2 ^ M) * price (x + l)
  have h₁ : ∑ l ∈ range (n + 1), g (L + l) ≤
      (∑ i ∈ range 16, swing i (S i) (Q i) (T i)) + z * D := by
    refine le_trans ?_ (add_le_add (interval_cost hm hn hu hs hq ht)
      (mul_le_mul_of_nonneg_left hd hz))
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun l _ => ?_
    unfold g
    rw [← Nat.add_assoc x L l]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (price_pos _).le).trans_eq (by ring)
  have h₂ : (∑ l ∈ range (M + 1), if L ≤ l ∧ l ≤ L + n then 0 else g l) ≤
      ∑ l ∈ range (M + 1), if L ≤ l ∧ l ≤ L + n then 0 else Swap.p M l * price (x + l) := by
    refine sum_le_sum fun l _ => ?_
    split
    · exact le_rfl
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (price_pos _).le
  rw [show (∑ l ∈ range (M + 1), g l) = _ from partition hl g]
  exact (add_le_add h₁ h₂).trans ((add_right_comm _ _ _).le.trans (add_le_add hb le_rfl))

end
end CollatzLocal.Narrow.Delayed
end
