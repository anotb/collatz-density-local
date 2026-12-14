module

public import Level.Count.Forecast.ForecastWait
public import Level.Count.Comparison.ActiveDefs
public import CollatzPosDens.Mixing.MxPushforward

/-!
# A bounded time test under reduction of a geometric suffix

Reducing a q-trit offset modulo 3ᵐ discards the last q−m letters from the
residue. Their durations remain in the test through independent convolution.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Active

open Finset CollatzPosDens Five

variable {F : ℕ → ℝ} {m q : ℕ}

private noncomputable def atom (m S : ℕ) (F : ℕ → ℝ) (x : ResidueGroup m) (w : Word) : ℝ :=
  (if dyadicRed m ⟨off w, off_mem_dyadicRationals w⟩ = x then
    ((2 : ℝ) ^ w.valSum)⁻¹ else 0) * F (S + w.valSum)

private theorem atom_summable (hF : ForecastTest F) (q S : ℕ) (x : ResidueGroup m) :
    Summable (fun w : {w : Word | w.length = q} => atom m S F x w.1) := by
  refine (hF.summable q S).of_nonneg_of_le (fun w => ?_) (fun w => ?_)
  · unfold atom
    exact mul_nonneg (by split <;> positivity) (hF _).1
  · unfold atom
    exact mul_le_mul_of_nonneg_right (by split <;> first | exact le_rfl | positivity) (hF _).1

private theorem collapse (h : m ≤ q) (S : ℕ) (hF : ForecastTest F) (x : ResidueGroup q) :
    proj m (suffixLaw q S F) x =
      (3 : ℝ) ^ m * ∑' w : {w : Word | w.length = q},
        atom m S F (residueReduction h x) w.1 := by
  have hc : ((3 : ℝ) ^ (q - m))⁻¹ * 3 ^ q = 3 ^ m := by
    rw [show (3 : ℝ) ^ q = 3 ^ (q - m) * 3 ^ m by rw [← pow_add, Nat.sub_add_cancel h]]
    exact inv_mul_cancel_left₀ (by positivity) _
  rw [proj_eq_fiberAvg h, fiberAvg, three_zpow_sub_eq_inv h]
  change ((3 : ℝ) ^ (q - m))⁻¹ *
    (∑ y : ResidueGroup q with residueReduction h y = residueReduction h x,
      (3 : ℝ) ^ q * ∑' w : {w : Word | w.length = q}, atom q S F y w.1) = _
  rw [← mul_sum, ← mul_assoc, hc]
  refine congrArg ((3 : ℝ) ^ m * ·) ?_
  rw [← Summable.tsum_finsetSum (fun y _ => atom_summable hF q S y)]
  refine tsum_congr fun w => ?_
  unfold atom
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, mem_filter, mem_univ, true_and,
    residueReduction_dyadicRed]

private theorem atom_append (S : ℕ) (F : ℕ → ℝ) (x : ResidueGroup m)
    (u v : Word) (hu : u.length = m) :
    atom m S F x (u ++ v) =
      (if dyadicRed m ⟨off u, off_mem_dyadicRationals u⟩ = x then
        ((2 : ℝ) ^ u.valSum)⁻¹ else 0) *
        (((2 : ℝ) ^ v.valSum)⁻¹ * F (S + u.valSum + v.valSum)) := by
  rw [atom, dyadicRed_off_append, dyadicRed_weight, hu, three_pow_self_residueGroup,
    zero_mul, zero_mul, add_zero, Word.valSum_append, pow_add, mul_inv, ← Nat.add_assoc]
  split <;> simp only [zero_mul, mul_assoc]

private theorem split_wait (n S : ℕ) (hF : ForecastTest F) (x : ResidueGroup m) :
    (∑' w : {w : Word | w.length = m + n}, atom m S F x w.1) =
      ∑' w : {w : Word | w.length = m}, atom m S (waitAvg n F) x w.1 := by
  have hs := atom_summable hF (m + n) S x
  rw [← (waitAppendEquiv m n).summable_iff] at hs
  rw [← (waitAppendEquiv m n).tsum_eq]
  symm
  refine HasSum.tsum_eq (hs.hasSum.prod_fiberwise fun u => ?_)
  change HasSum (fun v : {w : Word | w.length = n} => atom m S F x (u.1 ++ v.1))
    (atom m S (waitAvg n F) x u.1)
  simp only [atom_append S F x u.1 _ u.2]
  exact (hF.summable n (S + u.1.valSum)).hasSum.mul_left _

theorem suffixLaw_proj (h : m ≤ q) (S : ℕ) (hF : ForecastTest F) (x : ResidueGroup q) :
    proj m (suffixLaw q S F) x =
      suffixLaw m S (waitAvg (q - m) F) (residueReduction h x) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [collapse h S hF x, Nat.add_sub_cancel_left, split_wait n S hF]
  rfl

theorem suffixLaw_avg (hF : ForecastTest F) (q S : ℕ) :
    residueAvg q (suffixLaw q S F) = waitAvg q F S := by
  rw [residueAvg_def]
  change ((3 : ℝ) ^ q)⁻¹ *
    (∑ x : ResidueGroup q, (3 : ℝ) ^ q *
      ∑' w : {w : Word | w.length = q}, atom q S F x w.1) = _
  rw [← mul_sum, inv_mul_cancel_left₀ (by positivity),
    ← Summable.tsum_finsetSum (fun y _ => atom_summable hF q S y)]
  refine tsum_congr fun w => ?_
  simp only [atom, ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ite_true]

theorem suffixLaw_nonneg (hF : ForecastTest F) (q S : ℕ) (x : ResidueGroup q) :
    0 ≤ suffixLaw q S F x := by
  unfold suffixLaw
  exact mul_nonneg (by positivity) (tsum_nonneg fun _ =>
    mul_nonneg (by split <;> positivity) (hF _).1)

theorem suffixLaw_one (q S : ℕ) : suffixLaw q S (fun _ => 1) = refDensity q := by
  funext x
  rw [suffixLaw, refDensity, refLaw_eq_tsum_off,
    ENNReal.tsum_toReal_eq (fun w => by split_ifs <;> simp)]
  refine congrArg ((3 : ℝ) ^ q * ·) (tsum_congr fun w => ?_)
  split_ifs <;> simp

theorem suffixLaw_scaled {a : ℝ} {G : ℕ → ℝ} (hF : ForecastTest F) (hG : ForecastTest G)
    (h : ∀ t, a * F t ≤ G t) (q S : ℕ) (x : ResidueGroup q) :
    a * suffixLaw q S F x ≤ suffixLaw q S G x := by
  rw [suffixLaw, suffixLaw, mul_left_comm, ← tsum_mul_left]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine ((atom_summable hF q S x).mul_left a).tsum_le_tsum
    (fun w => ?_) (atom_summable hG q S x)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h _) (by split <;> positivity)

theorem suffixLaw_le_ref (hF : ForecastTest F) (q S : ℕ) (x : ResidueGroup q) :
    suffixLaw q S F x ≤ refDensity q x := by
  have h := suffixLaw_scaled (a := 1) (G := fun _ => 1) hF (fun _ => ⟨zero_le_one, le_rfl⟩)
    (fun t => by simpa using (hF t).2) q S x
  simpa only [suffixLaw_one, one_mul] using h

theorem suffixLaw_gap (hF : ForecastTest F) (q S : ℕ) :
    residueAvg q (fun x => refDensity q x - suffixLaw q S F x) = 1 - waitAvg q F S := by
  rw [residueAvg_sub, suffixLaw_avg hF, residueAvg_refDensity]

theorem clock_scaled {A : Finset CollatzPosDens.Level.FixedTime.BWord}
    {α : CollatzPosDens.Level.FixedTime.BWord → ℝ} {t j : ℕ} {a : ℝ} {G : ℕ → ℝ}
    (hα : Weighted A α) (hj : j ≤ 256) (hb : 0 ≤ booked A α t j) (ha : a ≤ 1)
    (hF : ForecastTest F) (hG : ForecastTest G) (h : ∀ i, a * F i ≤ G i) :
    a * clock A α t j F ≤ clock A α t j G := by
  rw [clock, clock, mul_add, mark, mark, mul_sum]
  refine add_le_add (sum_le_sum fun u hu => ?_) (mul_le_of_le_one_left hb ha)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (suffixLaw_scaled hF hG h _ _ _)
    (mul_nonneg (mul_nonneg (by unfold scale; positivity) (hα j hj _ hu).1) (rawTerm_nonneg _ _))

end CollatzLocal.Narrow.Active
end
