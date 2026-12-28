module

public import FourthEntry
public import FourthPay

/-!
# From booked crossings to the 120-bit visit

The crossing exponent can be two, four or more steps above the least
legal choice. For each canonical entry sum this geometric series before
taking any completion. The actual charges can use a smaller set and
arbitrary thinning in [0,1].
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

variable {N t D : ℕ}

/-- The entry prefix and the number of additional pairs of doublings. -/
abbrev CrossingIndex := BWord × ℕ

def crossingWord (i : CrossingIndex) : BWord :=
  i.1 ++ (List.replicate (2 * i.2) false ++ [true])

noncomputable def crossingPrice (i : CrossingIndex) : ℝ :=
  3 * 2 ^ 65 * (bwt (crossingWord i) : ℝ)

def crossingSource (t : ℕ) (i : CrossingIndex) : ℤ := (bsrc (crossingWord i) t).num

theorem crossingPrice_pos (i : CrossingIndex) : 0 < crossingPrice i :=
  mul_pos (by positivity) (Rat.cast_pos.mpr (bwt_pos _))

theorem shifted_weight (p : BWord) (h : ℕ) :
    crossingPrice (p,h) = 3 * 2 ^ 65 * canonical p * (1 / 4) ^ h := by
  have hz : bwt (List.replicate (2 * h) false) = (1/4 : ℚ) ^ h := by
    rw [bwt, show ones (List.replicate (2*h) false) = 0 by simp [ones, List.count_replicate],
      List.length_replicate, pow_mul, pow_zero, div_pow, one_pow]
    norm_num
  have ht : bwt [true] = 3 / 2 := by norm_num [bwt, ones]
  unfold crossingPrice crossingWord
  simp only [bwt_append, hz, ht, canonical]
  push_cast
  ring

private theorem geometric (k : ℕ) :
    (∑ h ∈ range k, (1 / 4 : ℝ) ^ h) + (4 / 3) * (1 / 4) ^ k = 4 / 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, pow_succ]
    linarith only [ih]

theorem grouped_price {P : Finset CrossingIndex} {q : CrossingIndex → ℝ}
    (h : ∀ i ∈ P, q i ≤ crossingPrice i) :
    (∑ i ∈ P, q i) ≤ 2 ^ 67 * ∑ p ∈ P.image Prod.fst, canonical p := by
  classical
  let k := P.sup Prod.snd + 1
  let A := P.image Prod.fst
  have hsub : P ⊆ A ×ˢ range k := by
    intro i hi
    exact mem_product.mpr ⟨mem_image_of_mem _ hi,
      mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hi))⟩
  refine (sum_le_sum h).trans ((sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => (crossingPrice_pos i).le)).trans ?_)
  rw [sum_product, mul_sum]
  refine sum_le_sum fun p _ => ?_
  simp only [shifted_weight, ← mul_sum]
  have hg : (∑ h ∈ range k, (1 / 4 : ℝ) ^ h) ≤ 4 / 3 := by
    rw [← geometric k]
    exact le_add_of_nonneg_right (by positivity)
  exact (mul_le_mul_of_nonneg_left hg
    (mul_nonneg (by positivity) (canonical_pos p).le)).trans_eq (by ring)

/-- The required analytic data before the approximation or completion step.
The trit depth can vary from one crossing to another, including zero. -/
def Bookings (D N t : ℕ) : Prop :=
  ∃ (P : Finset CrossingIndex) (q : CrossingIndex → ℝ) (m : CrossingIndex → ℕ),
    (∀ i ∈ P, First N t i.1) ∧ (∀ i ∈ P, q i ≤ crossingPrice i) ∧
    Accounts D P q m (crossingSource t)

theorem Bookings.visit (h : Bookings D N t) (ha : Approximation D)
    (ht : 0 < t) (hN : 2 ^ 1200 * t ≤ N) : Visit 1959 120 N t := by
  obtain ⟨P, q, m, hp, hq, hm⟩ := h
  refine visit_of_first (A := P.image Prod.fst) ht hN ?_ ?_
  · intro p h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    exact hp i hi
  have hb := (hm.mass ha).trans (mul_le_mul_of_nonneg_right (grouped_price hq) (by norm_num))
  linarith only [hb]

#print axioms shifted_weight
#print axioms grouped_price
#print axioms Bookings.visit

end CollatzLocal.Narrow.Fourth
end
