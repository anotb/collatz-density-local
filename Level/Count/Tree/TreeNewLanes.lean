module

public import Level.Count.Tree.TreeGather
public import Level.Count.Tree.TreeNewLift

/-! Lane-wise clipping and division for the projected table. -/

@[expose] public section
namespace CollatzLocal.Narrow.NewPack

open CollatzLocal.Batch

variable {n a b : ℕ} {f g : ℕ → ℕ}

private theorem comparison_bits (hf : ∀ i < n, f i < high) (hg : ∀ i < n, g i < high) :
    ((vec n g + mask n - vec n f) &&& mask n) >>> 63 =
      vec n (fun i => if f i ≤ g i then 1 else 0) := by
  have hlo (i : ℕ) (hi : i < n) : f i ≤ g i + high := by
    have := hf i hi
    omega
  have hhi : Fits n (fun i => g i + high - f i) := by
    intro i hi
    have := hg i hi
    change g i + high - f i < base
    rw [twice]
    omega
  have hm : mask n = vec n (fun _ => high) := copies high n
  have he : (vec n g + mask n - vec n f) &&& mask n =
      high * vec n (fun i => if f i ≤ g i then 1 else 0) := by
    rw [hm, vec_sum, vec_diff hlo, vec_mask hhi (const_fits (by decide)), vec_mul]
    refine vec_congr fun i hi => ?_
    rw [top_bit (hhi i hi)]
    change (if high ≤ g i + high - f i then high else 0) =
      high * (if f i ≤ g i then 1 else 0)
    unfold high
    split <;> split <;> omega
  rw [he,Nat.shiftRight_eq_div_pow,← high_two,Nat.mul_div_cancel_left _ (by decide)]

private theorem mask_ones (ha : a < base) : a &&& (base - 1) = a := by
  rw [base_two] at ha ⊢
  exact Nat.and_two_pow_sub_one_of_lt_two_pow ha

theorem minLanes_eq (hf : ∀ i < n, f i < high) (hg : ∀ i < n, g i < high) :
    minLanes n (vec n f) (vec n g) = vec n (fun i => min (f i) (g i)) := by
  let m := fun i => (base - 1) * (if f i ≤ g i then 1 else 0)
  have hm : Fits n m := by
    intro i _
    unfold m base
    split <;> decide
  have h₀ : Fits n f := fun i hi => (hf i hi).trans (by decide)
  have h₁ : Fits n g := fun i hi => (hg i hi).trans (by decide)
  have hsub (i : ℕ) (_hi : i < n) : g i &&& m i ≤ g i := Nat.and_le_left
  simp only [minLanes]
  rw [comparison_bits hf hg,vec_mul,vec_mask h₀ hm,vec_mask h₁ hm,vec_diff hsub,vec_sum]
  refine vec_congr fun i hi => ?_
  unfold m
  split
  next h => rw [mul_one,mask_ones (h₀ i hi),mask_ones (h₁ i hi),min_eq_left h]; omega
  next h => rw [mul_zero,Nat.and_zero,Nat.and_zero,min_eq_right (by omega)]; omega

theorem down_eq (hf : Fits n f) :
    down n (vec n f) = vec n (fun i => f i / 268435456) := by
  have he : vec n f - (vec n f &&& (268435455 * repeatOnes n)) =
      268435456 * vec n (fun i => f i / 268435456) := by
    have hm (i : ℕ) (_hi : i < n) : f i &&& 268435455 ≤ f i := Nat.and_le_left
    rw [copies,vec_mask hf (const_fits (by decide)),vec_diff hm,vec_mul]
    refine vec_congr fun i _ => ?_
    rw [show (268435455 : ℕ) = 2 ^ 28 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
      show (2 : ℕ) ^ 28 = 268435456 by decide]
    omega
  rw [down,he,Nat.shiftRight_eq_div_pow,show (2 : ℕ) ^ 28 = 268435456 by decide,
    Nat.mul_div_cancel_left _ (by decide)]

theorem packed_shrink (hf : ∀ i < n, f i ≤ 134217727) :
    down n (main * vec n f) = vec n (fun i => shrink (f i)) := by
  rw [vec_mul,down_eq]
  · rfl
  intro i hi
  change main * f i < base
  have := hf i hi
  unfold main base
  omega

theorem turn_eq (hf : ∀ i < n, f i ≤ 134217727)
    (hg : ∀ i < n, g i ≤ 386904479 * 134217727) :
    turn n (vec n f) (vec n g) = vec n (fun i => advance (f i) (g i)) := by
  have hleft (i : ℕ) (hi : i < n) : main * f i + g i < high := by
    have := hf i hi
    have := hg i hi
    unfold main high
    omega
  have hright (i : ℕ) (hi : i < n) : 220 * (main * f i) < high := by
    have := hf i hi
    unfold main high
    omega
  have hmin (i : ℕ) (hi : i < n) : min (main * f i + g i) (220 * (main * f i)) < high :=
    (min_le_left _ _).trans_lt (hleft i hi)
  have htop (i : ℕ) (_hi : i < n) : 134217727 * 268435456 < high := by decide
  simp only [turn]
  rw [copies,vec_mul,vec_sum,vec_mul,minLanes_eq hleft hright,minLanes_eq htop hmin,down_eq]
  · rfl
  intro i hi
  exact (min_le_left _ _).trans_lt (by decide : 134217727 * 268435456 < base)

end CollatzLocal.Narrow.NewPack
end
