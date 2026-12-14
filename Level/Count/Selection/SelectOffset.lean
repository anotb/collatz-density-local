module

public import Level.Five.KrawMoment
public import Level.FixedTime.Terminal

/-!
# An offset-tail estimate at the finite clock cutoff

At fixed suffix length n the mean offset is n/4. Summing over every
possible suffix length is affordable here since the multiplier of
a prepared head is at most 3^519 / 2^1028.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset Five CollatzPosDens.Level.FixedTime

private theorem offset_mean (n : ℕ) :
    (∑ v ∈ allWords n, ((2 : ℝ) ^ v.length)⁻¹ * (boff v : ℝ)) = (n : ℝ) / 4 := by
  have he : (∑ v ∈ allWords n, (boff v : ℝ)) = (2 : ℝ) ^ n * (1 / 4) * n := by
    have h := Kraw.boff_sum n (by norm_num : (0 : ℝ) ≤ 1)
    norm_num [Kraw.p] at h
    exact h
  have hw : (∑ v ∈ allWords n, ((2 : ℝ) ^ v.length)⁻¹ * (boff v : ℝ)) =
      ∑ v ∈ allWords n, ((2 : ℝ) ^ n)⁻¹ * (boff v : ℝ) := by
    refine sum_congr rfl fun v hv => ?_
    rw [mem_allWords.mp hv]
  rw [hw, ← mul_sum, he]
  field_simp

theorem offset_all_lengths (N : ℕ) :
    (∑ v ∈ wordsUpTo N, ((2 : ℝ) ^ v.length)⁻¹ * (boff v : ℝ)) ≤
      ((N : ℝ) + 1) * (N / 4 : ℝ) := by
  have hd : Set.PairwiseDisjoint (↑(range (N + 1)) : Set ℕ) allWords := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun _ hi hj =>
      hij ((mem_allWords.mp hi).symm.trans (mem_allWords.mp hj))
  rw [wordsUpTo, sum_biUnion hd]
  calc
    _ ≤ ∑ _i ∈ range (N + 1), (N / 4 : ℝ) := by
      refine sum_le_sum fun i hi => ?_
      rw [offset_mean]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (mem_range_succ_iff.mp hi)) (by norm_num)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

set_option exponentiation.threshold 1050 in
private theorem offset_factor (u : BWord) (hl : u.length = 1028) (hd : ones u ≤ 519) :
    (2 : ℝ) ^ 79 * (bwt u : ℝ) ≤ 1 / 10 ^ 20 := by
  have h : (bwt u : ℝ) ≤ 3 ^ 519 / 2 ^ 1028 := by
    unfold bwt
    rw [hl, Rat.cast_div, Rat.cast_pow, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_ofNat]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hd) (by positivity)
  exact (mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 ^ 79)).trans (by norm_num)

theorem offset_excess {u v : BWord} (hl : u.length = 1028) (hd : ones u ≤ 519)
    (hu : (boff u : ℝ) ≤ 59 / 64 + 1 / 2 ^ 67)
    (he : 59 / 64 + 1 / 2 ^ 67 + 1 / 2 ^ 79 < (boff (u ++ v) : ℝ)) :
    1 ≤ 1 / 10 ^ 20 * (boff v : ℝ) := by
  rw [boff_append, Rat.cast_add, Rat.cast_mul] at he
  have hb : 1 / 2 ^ 79 ≤ (bwt u : ℝ) * (boff v : ℝ) := by linarith only [hu, he]
  calc
    (1 : ℝ) = 2 ^ 79 * (1 / 2 ^ 79) := by norm_num
    _ ≤ 2 ^ 79 * ((bwt u : ℝ) * (boff v : ℝ)) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (offset_factor u hl hd) (Rat.cast_nonneg.mpr (boff_nonneg v))

/-- All failed clocks may be charged against the same set of prepared
heads. No independence condition on membership in A is required. -/
theorem native_offset_tail {A P : Finset BWord} {N : ℕ}
    (hp : ∀ u ∈ P, u.length = 1028 ∧ ones u ≤ 519 ∧ (boff u : ℝ) ≤ 59 / 64 + 1 / 2 ^ 67)
    (ha : ∀ w ∈ A, w.length ≤ N ∧ w.take 1028 ∈ P ∧
      59 / 64 + 1 / 2 ^ 67 + 1 / 2 ^ 79 < (boff w : ℝ)) :
    bmass A ≤ bmass P * (1 / 10 ^ 20 * (((N : ℝ) + 1) * (N / 4 : ℝ))) := by
  let splitWord (w : BWord) := (w.take 1028, w.drop 1028)
  let c (w : BWord) := ((2 : ℝ) ^ w.length)⁻¹
  let price (p : BWord × BWord) := c p.1 * (1 / 10 ^ 20 * (c p.2 * (boff p.2 : ℝ)))
  have hinj : Function.Injective splitWord := by
    intro u v he
    have := congrArg (fun p : BWord × BWord => p.1 ++ p.2) he
    simpa [splitWord] using this
  have hsub : A.image splitWord ⊆ P ×ˢ wordsUpTo N := by
    intro p h
    obtain ⟨w, hw, rfl⟩ := mem_image.mp h
    have hh : w.drop 1028 ∈ wordsUpTo N := by
      rw [mem_wordsUpTo, List.length_drop]
      exact (Nat.sub_le _ _).trans (ha w hw).1
    exact mem_product.mpr ⟨(ha w hw).2.1, hh⟩
  calc
    _ ≤ ∑ w ∈ A, price (splitWord w) := by
      refine sum_le_sum fun w hw => ?_
      obtain ⟨_, hP, he⟩ := ha w hw
      obtain ⟨hl, hd, hu⟩ := hp _ hP
      have ht := offset_excess (v := w.drop 1028) hl hd hu (by rw [List.take_append_drop]; exact he)
      have hprod : c w = c (w.take 1028) * c (w.drop 1028) := by
        have hlen := congrArg List.length (List.take_append_drop 1028 w)
        rw [List.length_append] at hlen
        unfold c
        rw [← hlen, pow_add, mul_inv]
      change c w ≤ _
      calc
        _ ≤ c w * (1 / 10 ^ 20 * (boff (w.drop 1028) : ℝ)) :=
          le_mul_of_one_le_right (by unfold c; positivity) ht
        _ = _ := by rw [hprod]; unfold price splitWord; ring
    _ = ∑ p ∈ A.image splitWord, price p := (sum_image hinj.injOn).symm
    _ ≤ ∑ p ∈ P ×ˢ wordsUpTo N, price p := by
      refine sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => ?_
      have h0 : 0 ≤ (boff p.2 : ℝ) := Rat.cast_nonneg.mpr (boff_nonneg _)
      unfold price c
      positivity
    _ = bmass P * (1 / 10 ^ 20 * ∑ v ∈ wordsUpTo N, c v * (boff v : ℝ)) := by
      rw [sum_product]
      simp only [price, ← mul_sum, bmass, c, ← sum_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by unfold bmass; positivity)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact offset_all_lengths N

theorem native_offset_scaled {A P : Finset BWord} {s : ℝ} (hs : 0 ≤ s)
    (hm : s * bmass P ≤ 0.751 * 86)
    (hp : ∀ u ∈ P, u.length = 1028 ∧ ones u ≤ 519 ∧ (boff u : ℝ) ≤ 59 / 64 + 1 / 2 ^ 67)
    (ha : ∀ w ∈ A, w.length ≤ 4223 ∧ w.take 1028 ∈ P ∧
      59 / 64 + 1 / 2 ^ 67 + 1 / 2 ^ 79 < (boff w : ℝ)) :
    s * bmass A ≤ 0.0000000004 := by
  refine (mul_le_mul_of_nonneg_left (native_offset_tail hp ha) hs).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hm (by positivity :
    (0 : ℝ) ≤ 1 / 10 ^ 20 * ((((4223 : ℕ) : ℝ) + 1) * (((4223 : ℕ) : ℝ) / 4)))).trans (by norm_num)

end CollatzLocal.Narrow
end
